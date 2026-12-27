#!/bin/zsh
# Everything except the agents; most of the time goes to Table 3 and the program search. usage: ./run_all.sh [cores]
set -e; set -o pipefail
cd "$(dirname "$0")"; P=${1:-14}; PY=$(whence -p "${PYTHON:-python3}" || true); PY=${PY:-${PYTHON}}; PY=${PY:a}; [[ -x $PY ]] || { echo "no Python interpreter: $PY"; exit 1; }
export VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1; mkdir -p out tables pilot/out
rm -f out/oneq_*.txt(N) out/search_*.csv(N) out/unstable_*.txt(N) out/weighted_*.txt(N) pilot/out/grid_*.npy(N)
( for f in check_kernel small_numbers limit_search limit_design; do echo "$f.py"; done
  for c in 0 -1 -2 -3; do echo "check_levels.py $c 1 4000"; done
  cat jobs_one.txt jobs_search.txt; for s in 1 2 3; do echo "weighted.py 2.5 2000 $s"; echo "weighted.py 0 2000 $s"; done ) | xargs -P $P -L 1 "$PY" -W ignore
( cd pilot; xargs -P $P -L 1 "$PY" -W ignore < ../jobs_grid.txt; "$PY" -W ignore analyse.py )
for x in "out/search_*.csv $(wc -l < jobs_search.txt)" "pilot/out/grid_*.npy $(wc -l < jobs_grid.txt)" "out/unstable_*.txt 16"; do set -- ${=x}; n=$(print -l ${~1}(N) | grep -c . || true); [[ $n -eq $2 ]] || { echo "expected $2 files $1, found $n"; exit 1; }; done
"$PY" -W ignore make_tables.py
