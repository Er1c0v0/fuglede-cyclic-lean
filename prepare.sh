#!/bin/sh
# Fetch only the Mathlib cache needed by the pinned dependency and local tests.
set -eu
cd "$(dirname "$0")"
lake env lean --version
upstream=".lake/packages/FugledeCyclic/FugledeCyclic"
test -d "$upstream"
modules=$(awk '$1=="public" && $2=="import" && $3 ~ /^Mathlib[.]/ {print $3}
                $1=="import" && $2 ~ /^Mathlib[.]/ {print $2}' \
    "$upstream"/*.lean Fuglede/*.lean review/*.lean review/equivalence/*.lean reverse/*.lean | LC_ALL=C sort -u)
test -n "$modules"
# The list consists of module identifiers, one per line.
# shellcheck disable=SC2086
lake exe cache get $modules
