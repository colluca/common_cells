# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Read the objectives of a translation and state their propositions in Lean.

An objective names a top module (the harness), a kind (`prove`, `cover` or `witness`) and a list
of roles, as described in [The objectives file](../verification.md#the-objectives-file).
[`read`][sv2lean.objectives.read] reads the objectives from that file, and
[`lower`][sv2lean.objectives.lower] states the proposition of an objective about its top
module. sv2lean knows nothing about what a harness checks, only how to turn its properties into
a proposition.
"""

import json
from pathlib import Path

import fastjsonschema

from .diagnostics import INPUT, TranslationError, unsupported

# The schema of an objectives file.
SCHEMA_PATH = Path(__file__).with_name('objectives.schema.json')
_validate = fastjsonschema.compile(json.loads(SCHEMA_PATH.read_text()))
# The flavors of properties that a role can apply to, as in the schema.
_FLAVORS = ('assert', 'assume')


def read(path):
    """Read the objectives from the JSON file at `path`, check them against the schema and
    return them.

    Each objective is returned as a dictionary, with the defaults of omitted fields filled in.
    Raise a [`TranslationError`][sv2lean.diagnostics.TranslationError] if the file cannot be
    read, is not JSON or does not match the schema. Also raise it if an objective sets
    `independent`, which the schema describes but sv2lean does not translate, or if a top module
    has two objectives of the same kind, since both would get the same Lean name.
    """
    try:
        data = json.loads(Path(path).read_text())
    except (OSError, ValueError) as e:
        raise TranslationError(None, 'objectives file {}: {}'.format(path, e), INPUT)
    try:
        specs = _validate(data)
    except fastjsonschema.JsonSchemaValueException as e:
        # fastjsonschema calls the whole document `data`.
        message = e.message.replace('data', 'objectives', 1)
        raise TranslationError(None, '{} (see {})'.format(message, SCHEMA_PATH), INPUT)
    seen = set()
    for spec in specs:
        if spec.get('independent'):
            raise unsupported(None, 'objective {}: the independence of assumptions from '
                              'signals (a predicate spec\'s domain) is not translated'.format(
                                  spec['top']))
        if (spec['top'], spec['kind']) in seen:
            raise TranslationError(None, 'objective {}: two {} objectives on the same top'.format(
                spec['top'], spec['kind']), INPUT)
        seen.add((spec['top'], spec['kind']))
    return specs


def _name(spec):
    """Return the Lean name of an objective, `<kind>_objective`, in the namespace of its top
    module.
    """
    return '{}_objective'.format(spec['kind'])

def _selected(prop, flavor, role):
    """Return whether `role` applies to the property `prop`, whose flavor is now `flavor`."""
    if flavor != role['flavor']:
        return False
    inst = tuple(x for x in role['instance'].split('.') if x)
    return prop.path[:len(inst)] == inst

def _remaining(props, roles):
    """Apply the roles of an objective to the properties of its top module, and return the
    assertions and assumptions that remain.

    `props` are the properties of the top module and of the instances inside it. A role applies
    to the properties of its `flavor` (assertions or assumptions) inside its `instance`, a path
    of instance names from the top module such as `a.b`, or `''` for the whole top module. This
    includes the properties that the instance states itself and those of the instances inside
    it. The `action` of the role turns these properties into assertions (`to_assert`) or
    assumptions (`to_assume`), or drops them (`remove`). The roles apply in order, each to the
    flavors that the earlier roles left.

    Return a list of pairs, each of a property and its new flavor, in the order of `props`.
    Covers are left out.
    """
    entries = [[p, p.flavor] for p in props if p.flavor in _FLAVORS]
    for role in roles:
        if role['action'] == 'remove':
            entries = [e for e in entries if not _selected(e[0], e[1], role)]
            continue
        for e in entries:
            if _selected(e[0], e[1], role):
                e[1] = 'assert' if role['action'] == 'to_assert' else 'assume'
    return [(p, f) for p, f in entries]

def _concurrent(top, modules):
    """Find a concurrent property in the module `top` or in a module it instantiates, directly
    or not.

    `modules` maps the name of each translated module to its translation. Return a pair of the
    name of the first module found to have a concurrent property and that property, or None if
    no module has one.
    """
    seen, todo = set(), [top.name]
    while todo:
        name = todo.pop(0)
        if name in seen:
            continue
        seen.add(name)
        m = modules[name]
        if m.untranslated:
            return name, m.untranslated[0]
        todo += m.deps
    return None

def lower(top, spec, modules):
    """State the proposition of the objective `spec` about its top module, `top`.

    `modules` maps the name of each translated module to its translation, as the lowering
    ([`lower`][sv2lean.lower]) produces it, and `top` is the translation of the top module.
    Return a pair of the Lean text of the objective and its entry in the manifest. The text
    defines `<kind>_objective`, which [`write`][sv2lean.emit.write] adds to the namespace of
    the top module.

    After the roles are applied, the remaining properties are split into those that read only
    parameters (from `initial` blocks) and those evaluated in a step. With `p` the parameters,
    of their declared types, the proposition is:

    - prove: `∀ p, SA p → wf p ∧ SG p ∧ ∀ inputs choices, DA → DG`;
    - cover: `∀ p, SA p → wf p ∧ SG p ∧ ∃ inputs choices, DA ∧ C`;
    - witness: `∃ p, SA p ∧ wf p ∧ SG p ∧ ∃ inputs choices, DA ∧ C`.

    `SA` and `SG` are the parameter-only assumptions and assertions, and `DA` and `DG` are the
    other assumptions and assertions. `C` are the covers of the top module itself, and `wf`
    states the well-formedness and definedness obligations of the translation. See [What an
    objective states](../verification.md#what-an-objective-states) for the details.

    Raise a [`TranslationError`][sv2lean.diagnostics.TranslationError] if the top module is
    sequential, if it or a module it instantiates has a concurrent property, if a prove
    objective has covers, or if a cover or witness objective has no covers in the top module
    itself that are evaluated in a step.
    """
    if top.sequential:
        raise unsupported(None, 'objective of the sequential harness {}'.format(top.name))
    found = _concurrent(top, modules)
    if found:
        owner, prop = found
        raise unsupported(prop.loc, 'objective of {}: concurrent property {} of {} is not '
                          'translated'.format(top.name, prop.label, owner))
    covers = [p for p in top.props if p.flavor == 'cover']
    if spec['kind'] == 'prove' and covers:
        raise unsupported(None, 'cover {} in a proof objective'.format(covers[0].label))
    if spec['kind'] != 'prove':
        if not covers or any(p.path for p in covers) or any(p.static for p in covers):
            raise unsupported(None, '{} objective of {}: needs covers of the top module '
                              'itself, evaluated in a step'.format(spec['kind'], top.name))
    rest = _remaining(top.props, spec.get('roles', []))
    sa = [p for p, f in rest if f == 'assume' and p.static]
    sg = [p for p, f in rest if f == 'assert' and p.static]
    da = [p for p, f in rest if f == 'assume' and not p.static]
    dg = [p for p, f in rest if f == 'assert' and not p.static]

    def static(p):
        return '{} p = 1#1'.format(p.accessor)

    def runtime(p):
        return '{} p i c = 1#1'.format(p.accessor)

    def conj(xs, sep=' ∧\n      '):
        return sep.join('({})'.format(x) if len(xs) > 1 else x for x in xs)

    concl = ['wf p'] + [static(p) for p in sg]
    if spec['kind'] == 'prove':
        if dg:
            inner = '∀ (i : Inputs p) (c : Choices p),\n      '
            if da:
                inner += '{} →\n      '.format(conj([runtime(p) for p in da]))
            inner += conj([runtime(p) for p in dg])
            concl.append(inner)
    else:
        concl.append('∃ (i : Inputs p) (c : Choices p),\n      ' +
                     conj([runtime(p) for p in da + covers]))
    if spec['kind'] == 'witness':
        # The parameter-only assumptions are conjuncts, not a premise.
        body = '  ∃ p : Params,\n    ' + ' ∧\n    '.join([static(p) for p in sa] + concl)
    else:
        premise = conj([static(p) for p in sa], ' ∧\n    ')
        head = '  ∀ p : Params,\n' + ('    {} →\n'.format(premise) if sa else '')
        body = head + '    ' + ' ∧\n    '.join(concl)

    def lines(title, ps):
        if not ps:
            return ['{}: none.'.format(title)]
        return ['{}:'.format(title)] + ['- `{}` ({}): `{}`'.format(
            '.'.join(p.path + (p.label,)), p.loc, p.text) for p in ps]
    doc = ['The {} objective of the harness `{}`, from its roles:'.format(spec['kind'],
                                                                         top.name)]
    doc += ['- {} {} in `{}`'.format(r['action'], r['flavor'], r['instance'] or '(all)')
            for r in spec.get('roles', [])] or ['- (no roles)']
    doc += [''] + lines('Parameter-only assumptions', sa) + lines(
        'Parameter-only assertions', sg) + lines('Assumptions', da) + lines('Assertions', dg)
    if spec['kind'] != 'prove':
        doc += lines('Covers', covers)
    text = '/-- {} -/\ndef {} : Prop :=\n{}\n'.format('\n'.join(doc), _name(spec), body)

    def entry(p):
        return {'path': '.'.join(p.path), 'label': p.label, 'static': p.static,
                'accessor': '{}.{}'.format(top.ns, p.accessor), 'location': p.loc,
                'text': p.text}
    manifest = {
        'top': top.name, 'kind': spec['kind'], 'roles': spec.get('roles', []),
        'static_assumptions': [entry(p) for p in sa],
        'static_assertions': [entry(p) for p in sg],
        'assumptions': [entry(p) for p in da], 'assertions': [entry(p) for p in dg],
        'covers': [entry(p) for p in covers] if spec['kind'] != 'prove' else [],
        'lean': {'objective': '{}.{}'.format(top.ns, _name(spec)), 'module': top.lean_module}}
    return text, manifest
