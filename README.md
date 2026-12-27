# The Price of Data-Driven Discovery: Selective Inference After Black-Box Search

Paper, proofs, code and pilot records. Author: **Yigit Okar** (Care AI).

A black-box algorithm, such as an AI agent, searches *N* rows of data and names a question. How many rows must be kept from it to test the question, given that it was asked? For some algorithms, and for effects that the data can only just detect, at least order √*N*. That order is enough to keep power above the level for every algorithm that would have asked with probability bounded away from zero if the effect were absent; for others a fixed share of the data can be necessary. The test is exact in finite samples. It needs reruns that return to the question. In our pilot, coding agents that could choose their own cutoffs did so in 7 percent of the reruns, and we judge the test not yet practical for open-ended search by language models.

## Status

- **Made with heavy use of AI.** Claude (Anthropic) did most of the work, with help from GPT-6 models (OpenAI): the test, the theorems and proofs, the code and most of the text. The author commissioned the survey of open problems, chose the question, asked for the pilot, narrowed the paper after it, and takes responsibility for the content. The section "How this paper was made" in the paper gives the details.
- **No human has yet checked the proofs line by line**, and they are not formalized. Independent runs of both systems checked them. If you want to check them, start with [`guide/proof_guide.pdf`](guide/proof_guide.pdf), a short reading guide to the proof of Theorem 4. Corrections are welcome as issues.

## Contents

| Folder | Content |
|---|---|
| `paper/` | `main.pdf`: paper, appendix with the proofs, and supplement in one file. LaTeX sources; `build.sh` compiles them and the guide with [Tectonic](https://tectonic-typesetting.github.io) |
| `guide/` | reading guide to the proof of Theorem 4, and `check_steps.py`, which checks single steps of the proof numerically. Run from the root of the repository: `python guide/check_steps.py A0` (parts A0 to A6, B, C, I0 to I7; each overwrites its `guide/checks_*.txt`), then `python guide/make_table.py` |
| `replication/` | all simulations with saved output, the records of the pilot with coding agents, and the scripts that build the tables; see [`replication/README.md`](replication/README.md) |

`replication/run_all.sh 14` reruns every simulation on 14 cores and rebuilds the tables (zsh, Python 3.9 or later, numpy, scipy). The agents are not rerun; their answers are in `replication/pilot/records/`. The data of the pilot are simulated.

## License

Code, saved output and pilot records (everything in `replication/`, and the scripts and their output in `guide/`): MIT (see `LICENSE`). Text of the paper and the guide: copyright the author.
