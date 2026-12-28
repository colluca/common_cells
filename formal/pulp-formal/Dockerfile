# syntax=docker/dockerfile:1
# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51

# An image with pulp-formal, ready to prove IPs with the yosys and sv2lean backends. It has:
# - Yosys with the slang plugin, SymbiYosys, Yices and Bender, copied from IIC-OSIC-TOOLS
#   (https://github.com/iic-jku/iic-osic-tools);
# - pulp-formal and sv2lean, installed from their lockfiles;
# - the pinned Lean toolchain, with sv2lean's Lean package (SVCore and ASIClib) already built.
# It has no Jasper, so the jasper backend does not run in it.
#
# Build it from the root of this repository:
#
#     docker build -t pulp-formal .
#
# sv2lean comes from its repository, at the revision in SV2LEAN_GIT. To build with a local
# copy of sv2lean instead, give its directory as the sv2lean build context:
#
#     docker build -t pulp-formal --build-context sv2lean=../sv2lean .
#
# Run it on the current directory. With --user, the files it writes there belong to you:
#
#     docker run --rm -it --user "$(id -u):$(id -g)" -v "$PWD:/work" pulp-formal

# IIC-OSIC-TOOLS, a monthly release pinned by its digest. It is large, with PDKs and tools for
# the whole design flow, so what the image needs from it is gathered in /opt/yosys and
# /opt/bin, and only that is copied. -L copies the slang plugin itself, instead of a link.
FROM hpretl/iic-osic-tools:2026.12@sha256:2a21dd4f866df8b10a2ec1754348306339087e0315be6b7915a699a2aa869c19 AS iic-osic-tools
USER root
RUN mkdir -p /opt/yosys/bin /opt/yosys/share /opt/bin \
 && cd /foss/tools/yosys/bin \
 && cp yosys yosys-abc yosys-smtbmc yosys-witness sby yices yices-smt2 /opt/yosys/bin/ \
 && cp -rL /foss/tools/yosys/share/yosys /opt/yosys/share/ \
 && cp -L /foss/tools/bin/bender /foss/tools/bin/uv /opt/bin/

# The sources of sv2lean, at the root of this stage, as in a local copy given with
# --build-context, which replaces this stage.
FROM scratch AS sv2lean
ARG SV2LEAN_GIT=https://github.com/pulp-platform/sv2lean.git#main
ADD ${SV2LEAN_GIT} /

# The Ubuntu release of IIC-OSIC-TOOLS, whose libraries its tools are linked to.
FROM ubuntu:24.04

ARG ELAN_VERSION=4.5.0

# Lake needs git to fetch ASIClib. make is for the Makefiles of the projects run in the image.
# SymbiYosys needs Python with click, and Yosys the libraries.
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git make \
      python3 python3-click \
      libffi8 libgmp10 libpython3.12t64 libreadline8t64 libtcl8.6 libtomlplusplus3t64 zlib1g \
 && rm -rf /var/lib/apt/lists/*

# Yosys finds its share directory, and SymbiYosys its Python modules, relative to bin.
COPY --from=iic-osic-tools /opt/yosys /opt/yosys
COPY --from=iic-osic-tools /opt/bin /usr/local/bin
ENV PATH=/opt/yosys/bin:$PATH

# elan, with the Lean toolchain of sv2lean's Lean package as its default. Everything is
# installed under /opt, so any user the container runs as can read it.
ENV ELAN_HOME=/opt/elan \
    PATH=/opt/elan/bin:$PATH
COPY --from=sv2lean lean/lean-toolchain /tmp/lean-toolchain
RUN curl -sSfL "https://github.com/leanprover/elan/releases/download/v${ELAN_VERSION}/elan-$(uname -m)-unknown-linux-gnu.tar.gz" \
      | tar -xz -C /tmp \
 && /tmp/elan-init -y --no-modify-path --default-toolchain "$(cat /tmp/lean-toolchain)" \
 && rm /tmp/elan-init /tmp/lean-toolchain

# sv2lean's Lean package, built here once. pulp-formal checks proofs against these compiled
# modules, and cannot build them itself when the container runs as another user.
COPY --from=sv2lean lean /opt/sv2lean/lean
RUN cd /opt/sv2lean/lean && lake build

# Each tool in its own environment with the dependencies of its lockfile, without the test and
# docs extras. The tools are installed in editable mode, as sv2lean finds its Lean package next
# to its sources.
COPY --from=sv2lean pyproject.toml uv.lock README.md /opt/sv2lean/
COPY --from=sv2lean src /opt/sv2lean/src
COPY pyproject.toml uv.lock README.md /opt/pulp-formal/
COPY src /opt/pulp-formal/src
RUN for tool in sv2lean pulp-formal; do \
      UV_PROJECT_ENVIRONMENT="/opt/venvs/$tool" uv sync --project "/opt/$tool" --locked \
        --no-default-groups --no-cache --python 3.12 \
      && ln -s "/opt/venvs/$tool/bin/$tool" /usr/local/bin/; \
    done

WORKDIR /work
CMD ["bash"]
