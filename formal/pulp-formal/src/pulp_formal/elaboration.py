# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The elaborated designs of a configuration. slang's AST, without a netlist, gives the
modules instantiated inside the DUT, and the ports and parameters of other modules, such as
their specs. Once the specs of those submodules are bound to them, the netlists of the DUT
and of the spec are elaborated and saved, for the checks and the proofs."""

import dataclasses
import shutil

from . import yosys
from .report import ERROR, TIMEOUT
from .util import run_cmd


class ElaborationError(Exception):
    """The sources could not be elaborated: `status` is ERROR, or TIMEOUT."""

    def __init__(self, message, status=ERROR):
        super().__init__(message)
        self.status = status


@dataclasses.dataclass
class Design:
    """The netlists of a configuration, with their hierarchy kept."""
    dut: yosys.Netlist   # the DUT, with the specs of its submodules bound
    spec: yosys.Netlist  # the spec; for an RTL-as-spec DUT, its RTL alone, without the specs
                         # of its submodules
    dut_il: str          # the paths of their netlists, saved as RTLIL once their processes
    spec_il: str         # are converted, for the checks and proofs to load

    @property
    def ports(self):
        """The elaborated ports of the DUT, {name: (direction, width)}."""
        return self.dut.ports


def submodules(job):
    """The modules instantiated inside the DUT of `job`, at any depth, in its configuration:
    sorted, each once."""
    [top] = read(job, [job.scope['dut']], job.cfg)
    return sorted({inst.definition for inst in top.descendants()})


def read(job, tops, cfg):
    """The modules `tops`, elaborated with the parameter values `cfg` from the file list of
    `job`: their yosys.Instance in the AST."""
    script = 'plugin -i slang.so; ' + yosys.read_ast(job.scope['flist'], cfg, tops)
    rc, out = run_cmd(job.yosys + ['-q', '-p', script], job.workdir, job.timeout)
    if rc is None:
        raise ElaborationError('yosys timed out reading the AST of {}'.format(
            ', '.join(tops)), TIMEOUT)
    try:
        if rc != 0:
            raise ValueError(out.strip()[-2000:])
        found = yosys.parse_ast(out)
    except (ValueError, KeyError) as e:
        raise ElaborationError('no AST of {}: {}'.format(', '.join(tops), e))
    if sorted(i.definition for i in found) != sorted(tops):
        raise ElaborationError('the AST has the top modules {}, not {}'.format(
            sorted(i.definition for i in found), sorted(tops)))
    return found


def netlists(job, sources):
    """The Design of `job`: the DUT, read with the extra `sources` (paths), which bind the
    specs of its submodules, and the spec, read without them."""
    wd = job.workdir / 'elaboration'
    # Results of an earlier run must not be read as those of this one.
    shutil.rmtree(str(wd), ignore_errors=True)
    wd.mkdir(parents=True)
    (wd / 'netlists.ys').write_text('\n'.join([
        'plugin -i slang.so',
        yosys.read_slang(job.scope['flist'], job.cfg, job.scope['dut'], sources),
        'proc',
        'write_json dut.json',
        'write_rtlil dut.il',
        'design -reset',
        yosys.read_slang(job.scope['flist'], job.cfg, job.scope['spec']),
        'proc',
        'write_json spec.json',
        'write_rtlil spec.il',
        '']))
    rc, out = run_cmd(job.yosys + ['-q', '-l', 'netlists.log', 'netlists.ys'], wd, job.timeout)
    if rc is None:
        raise ElaborationError('yosys timed out', TIMEOUT)
    try:
        if rc != 0:
            raise ValueError(out.strip()[-2000:])
        return Design(yosys.read_netlist(wd / 'dut.json', job.scope['dut']),
                      yosys.read_netlist(wd / 'spec.json', job.scope['spec']),
                      str(wd / 'dut.il'), str(wd / 'spec.il'))
    except (OSError, ValueError, KeyError) as e:
        raise ElaborationError(str(e))
