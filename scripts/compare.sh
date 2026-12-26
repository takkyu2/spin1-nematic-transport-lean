#!/usr/bin/env bash
# Run Lean's default kernel and the verified con-ron checker via Lake Comparator.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# == 0 ]] || { echo 'usage: scripts/compare.sh' >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
root=$(pwd -P)
prefix=$(lean --print-prefix)
if [[ -x /opt/palomar/bin/con-ron ]]; then
  con_ron=/opt/palomar/bin/con-ron
elif [[ -x "$prefix/bin/con-ron" ]]; then
  con_ron="$prefix/bin/con-ron"
else
  echo 'Missing con-ron executable (/opt/palomar/bin/con-ron or toolchain bin/con-ron)' >&2
  exit 2
fi
mkdir -p .lake/audit
temp=$(mktemp -d "$root/.lake/audit/comparator.XXXXXXXX")
config="$temp/config.json"
trap 'rm -f -- "$config" "$temp/targets"; rmdir "$temp" 2>/dev/null || true' EXIT

verified_path=$(CON_RON_BIN="$con_ron" python3 -B scripts/check.py --prepare-exports "$temp")
exports=$(mktemp -d "$root/.lake/audit/exports.XXXXXXXX")
echo "Fresh exports from the verified build in $exports"

# Use the same declarations and bundled exporter as Lake. Both inputs are
# freshly exported from verify.sh's private build, with its hashes rechecked.
judge='
set -euo pipefail
dir=$1
cfg=$2
path=$3
shift 3
read -r -a targets < "$(dirname "$cfg")/targets"
for module in Challenge Solution; do
  echo "Exporting $module"
  LEAN_PATH="$path" leanexport "$module" -- "${targets[@]}" > "$dir/$module.ndjson"
  wc -c "$dir/$module.ndjson"
done
lake comparator --config "$cfg" \
  --challenge-from-export "$dir/Challenge.ndjson" \
  --solution-from-export "$dir/Solution.ndjson" "$@"
'
# Exports are fresh. Kernel replay uses only the configured external checker
# in addition to Lean's built-in kernel.
PATH="$prefix/bin:/opt/palomar/bin:/usr/local/bin:$PATH" /bin/bash --noprofile --norc \
    -c "$judge" compare "$exports" "$config" "$verified_path"
