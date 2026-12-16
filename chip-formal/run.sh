#!/usr/bin/env bash
# Run the chip checks: ./run.sh [sby-file] [task...]
#   ./run.sh                          all tasks of rrc_counter.sby
#   ./run.sh rrc_counter.sby bmc      one task
# Needs the YosysHQ OSS CAD Suite (sby, yosys with the slang plugin, bitwuzla) on PATH.
# BAOCHIP_RTL may point to an existing baochip-1x checkout; otherwise it is cloned at the pinned commit.
set -euo pipefail
cd "$(dirname "$0")"

RTL_REPO=https://github.com/baochip/baochip-1x.git
RTL_COMMIT=750f0e8

if [ ! -e baochip-1x ]; then
    if [ -n "${BAOCHIP_RTL:-}" ]; then
        ln -s "$BAOCHIP_RTL" baochip-1x
    else
        git clone -q "$RTL_REPO" baochip-1x
        git -C baochip-1x checkout -q "$RTL_COMMIT"
    fi
fi

have=$(git -C baochip-1x rev-parse --short=7 HEAD)
[ "$have" = "$RTL_COMMIT" ] || echo "warning: baochip-1x is at $have, checks were written for $RTL_COMMIT" >&2

# The F6/F7 fix, checked by the 'fixed' tasks of rrc_acl.sby and rrc_data.sby.
if [ ! -e env/rrc_fixed.sv ] || [ env/rrc_fix.patch -nt env/rrc_fixed.sv ]; then
    patch -s -o env/rrc_fixed.sv baochip-1x/rtl/modules/rrc/rtl/rrc.sv env/rrc_fix.patch
fi

sby_file=${1:-rrc_counter.sby}
shift || true
sby -f "$sby_file" "$@"
