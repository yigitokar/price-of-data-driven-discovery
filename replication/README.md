# Replication package: The Price of Data-Driven Discovery

`./run_all.sh 14` reruns every simulation on 14 cores and rebuilds the tables (zsh, Python 3.9 or later, numpy, scipy; set `PYTHON` to choose the interpreter). Seeds and numbers of runs are fixed, so the output is reproducible up to library versions. The agents are not rerun: their answers are in `pilot/records/`.

| Result | Script | Saved output |
|---|---|---|
| Table 1, one question | `one_question.py power` | `out/oneq_power_*` |
| Table 2, limit of a search over K questions | `limit_search.py` | `out/limit.csv` |
| Table 3, search over 24 questions | `search_rct.py` | `out/search_*` |
| Table 3, last row | `limit_design.py` | `out/limit_design.txt` |
| Table 4, reruns on subsamples / secret tilt | `unstable.py` / `one_question.py unstable` | `out/unstable_*` / `out/oneq_unstable_*` |
| Table 4, check of the grid of levels | `check_levels.py` | `out/levels_*` |
| Table 5 and the pilot's numbers in text and supplement (all arms, sign and t-tests, flawed answers, t-statistics in the rerun files, complete test) | `pilot/analyse.py` | `pilot/records/summary.txt` |
| Program search over 10,615 pairs | `pilot/grid_search.py` | `pilot/out/grid_*` |
| Table S1, size | `one_question.py size` | `out/oneq_size_*` |
| Weighted reruns | `weighted.py` | `out/weighted_*` |
| Guaranteed power, 57 and 141 rows, 94 percent, 60 kept proposals, limits of Theorem 4(b), conditional size of Bonferroni | `small_numbers.py` | `out/small_numbers.txt` |
| The four samplers against enumeration | `check_kernel.py` | `out/check_kernel.txt` |
| Bodies of Tables 1 to 4, S1 and the program search; numbers with standard errors | `make_tables.py` | `tables/`, `tables/numbers.txt` |

`pilot/design.md` is a shortened translation of the design of the pilot, with the deviations and the planned measures that the paper does not report. `pilot/agents.js` holds the prompts and the runner script; it runs in [Megaswarm](https://www.npmjs.com/package/megaswarm), a tool for multi-agent workflows, which supplies `agent`, `parallel`, `phase` and `args`. `unstable.py` is our own implementation of the correction in arXiv 2611.23174 and not the code of its authors.

Jobs are listed one per line (`script arguments`): `jobs_one.txt` for Tables 1, S1 and the last row of Table 4, `jobs_search.txt` for Table 3, `jobs_grid.txt` for the program search. Table 5 and the last row of Table 3 are typed into the paper from `pilot/records/summary.txt` and `out/limit_design.txt`. Two numbers come from the run logs and not from a script: 62 of Luna's 140 first-stage runs failed at the first attempt, and the number of attempts per run.

The data of the pilot are rebuilt from seeds; `analyse.py` checks that the rebuilt secret tilts equal the recorded ones.
