#!/usr/bin/env bash
# Run on a new directory. Defaults to small checks only.
set -euo pipefail
if [[ $# -ne 1 && $# -ne 3 ]]; then
  echo "Usage: $0 output_directory [bound modulus_hint]" >&2
  exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
cd "$1"
export PYTHONDONTWRITEBYTECODE=1
for x in pairs graph rim ratio triple; do
  "${CXX:-c++}" -O3 -march=native -std=c++20 -Wall -Wextra -funroll-loops "$src/$x.cpp" -o "$x"
done
four() {
  local n=$1 k=$2 file=$3 ratios=$4 count
  count=$(wc -l <"$file")
  ./graph "$n" "$k" "$count" <"$file" >"g$file"
  tail -1 "g$file"
  ./rim "$n" "$k" "$count" <"$file" >"rim$file"
  tail -1 "rim$file"
  ./ratio "$n" "$k" <"$ratios" >"r$file"
  if [[ $n -le 3000 ]]; then
    python3 "$src/direct.py" "$file" "r$file" "$k"
  fi
  if [[ $n -le 1200 ]]; then
    python3 "$src/fill.py" "r$file" "$k" confirm
  else
    python3 "$src/fill.py" "r$file" "$k"
  fi
}
if [[ $# -eq 3 ]]; then
  ./pairs "$2" "$3" >"p$2"
  four "$2" 3 "p$2" "p$2"
  ./triple "$2" <"p$2" >"trip$2"
  tail -1 "trip$2"
  exit
fi
python3 "$src/plant.py"
four 16 1 plant1 primitive1
four 1000 2 plant2 primitive2
for n in 12 40 100 1200 3000 20000; do
  ./pairs "$n" >"p$n" 2>"p$n.log"
  if [[ $n -ge 1200 ]]; then
    four "$n" 3 "p$n" "p$n"
  fi
done
python3 "$src/check.py"
python3 "$src/rim_check.py"
python3 "$src/check.py" gen 12 1 >ts12
python3 "$src/check.py" gen 52 2 >ts52
./triple 12 1 <ts12 >trits12
./triple 52 2 <ts52 >trits52
./triple 1200 <p1200 >trip1200
python3 "$src/triple_check.py"
echo "All comparisons passed."
