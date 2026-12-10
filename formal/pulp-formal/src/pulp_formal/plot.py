# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Charts of the global metrics of `status`. The only module that needs matplotlib,
which is an optional dependency: `pip install 'pulp-formal[plot]'`."""

from .gate import OBLIGATIONS
from .status import UNKNOWN_KIND

# Categorical colours, in fixed order, and the grey of the rest. Text is never in these.
COLORS = ('#257de0', '#f47230', '#00b894')
REST = '#d0d0d0'
TEXT = '#1f1f1f'
MUTED = '#6f6f6f'
# The colour of each kind of spec follows the kind, whichever kinds are present.
KIND_COLORS = dict(zip(OBLIGATIONS, COLORS), **{UNKNOWN_KIND: REST})


def plot(metrics, path):
    """Write the charts of `metrics` (see `status.metrics`) to `path`, in the format of its
    extension: two pies, of the verified IPs and of the IPs covered by formal by kind of spec,
    and below them the size of each separate spec relative to its RTL, if any."""
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt

    sizes = metrics['sizes']
    bars = 0.6 + 0.4 * len(sizes) if sizes else 0
    fig = plt.figure(figsize=(10, 5 + bars))
    grid = fig.add_gridspec(2 if sizes else 1, 2, height_ratios=[5, bars] if sizes else [5])
    verified, kinds = fig.add_subplot(grid[0, 0]), fig.add_subplot(grid[0, 1])
    total, done = metrics['ips'], metrics['verified']
    _pie(verified, [('verified', done, COLORS[0]), ('not verified', total - done, REST)],
         'Verified IPs: {} of {}'.format(done, total))
    covered = sum(metrics['kinds'].values())
    _pie(kinds, [(kind, n, KIND_COLORS[kind]) for kind, n in metrics['kinds'].items()],
         'IPs covered by formal: {}'.format(covered))
    if sizes:
        _sizes(fig.add_subplot(grid[1, :]), sizes)
    fig.tight_layout()
    fig.savefig(str(path), dpi=150)
    plt.close(fig)


def _pie(ax, slices, title):
    """One pie of the slices (label, count, colour) that are not empty; each is labelled
    with its name, count and share."""
    slices = [s for s in slices if s[1]]
    ax.set_title(title, color=TEXT, fontsize=13)
    ax.axis('equal')
    if not slices:
        ax.text(0, 0, 'none', ha='center', va='center', color=TEXT)
        ax.axis('off')
        return
    total = sum(n for _, n, _ in slices)
    ax.pie([n for _, n, _ in slices], colors=[c for _, _, c in slices], startangle=90,
           counterclock=False, labels=['{}\n{} ({:.0%})'.format(name, n, n / total)
                                       for name, n, _ in slices],
           labeldistance=1.15, textprops={'color': TEXT, 'fontsize': 11},
           wedgeprops={'edgecolor': 'white', 'linewidth': 2})


def _sizes(ax, sizes):
    """One bar per IP: the lines of code of its spec relative to those of its RTL, smallest
    first, with a reference line where both are as long."""
    ratios = sorted(((spec / rtl if rtl else 0, ip, spec, rtl)
                     for ip, (spec, rtl) in sizes.items()), reverse=True)
    y = range(len(ratios))
    ax.barh(y, [r[0] for r in ratios], height=0.6, color=COLORS[0], zorder=2)
    ax.set_yticks(list(y))
    ax.set_yticklabels([r[1] for r in ratios], color=TEXT)
    top = max(1, max(r[0] for r in ratios)) * 1.3
    ax.set_xlim(0, top)
    ax.axvline(1, color=MUTED, linestyle='--', linewidth=1, zorder=1)
    for i, (ratio, _, spec, rtl) in enumerate(ratios):
        # On a white box, so that the reference line does not cross it.
        ax.text(ratio + top * 0.01, i, '{:.2f}x ({}/{})'.format(ratio, spec, rtl),
                va='center', color=TEXT, fontsize=9, zorder=3,
                bbox={'facecolor': 'white', 'edgecolor': 'none', 'pad': 1})
    ax.set_title('Spec size relative to RTL, in lines of code (dashed: as long as the RTL)',
                 color=TEXT, fontsize=13)
    ax.tick_params(colors=MUTED)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
