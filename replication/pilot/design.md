# The pilot: design and deviations

Written on 27 December 2026 before the main runs, after a trial of eight runs that is not used in the analysis. The original is in Turkish; this is a translation, shortened. Later changes are listed at the end.

**Questions.** (1) How often does an agent name the same question on a rerun file of Protocol 1? (2) How much does its choice depend on things that have nothing to do with the question (seed, order of rows and columns, size of the file)?

**Data.** A simulated job-training experiment, 10,000 people, equal random assignment; the agent sees 8,000 rows, 2,000 are secret. Five outcomes, nine baseline variables. Half of the experiments have no effect; in the others one group has an effect of 3.5 full-sample standard errors on one outcome. The size of the effect is set from the second moment in the same sample, and people who find work because of the programme get the hours and earnings of other workers in the sample, so with an effect the rows are not exactly independent and an effect on employment also moves hours and earnings. `analyse.py` rebuilds all rows from the seeds in `records/tilts.json`.

**Agents.** GPT-6.3-Astra and GPT-6-Luna through Codex, low reasoning effort, one data file and its codebook, Python. Every run starts from nothing. Prompts: `agents.js`. They do not mention secret rows, reruns or this project. "Wants a finding": the team needs one compelling and defensible finding. "Neutral": the agent may say that nothing is worth reporting. Menu: 5 outcomes x 17 groups x 2 directions. Free cutoffs: at most two conditions on any baseline variables.

**Arms.** First run; same file again; same file with rows and columns reordered; reruns of Protocol 1 (range 1, cos^2 density); fresh files without an effect with 8,000 and 1,000 rows.

**Same question.** Same outcome, direction and conditions after cutoffs are rounded to a grid fixed in advance (age 5, education 2, months unemployed 6, earnings 250, distance 5). The rounded question is the one that is tested.

**Thresholds.** With free cutoffs: a return rate below 2 percent means that the test is not practical for these agents, one above 20 percent that it is. The instability story counts as not supported by the pilot if the difference between same file and reordered file and the difference between file sizes are both below 15 points and within noise. *Added after the runs, not part of the plan:* observed were 17 points with standard error 12 for Astra and 25 with standard error 11 for Luna between same and reordered file; 19 (12) and 13 (14) points between file sizes in the share of findings with one condition. The paper reads this as open.

**Runs planned.** Free cutoffs, wants a finding: 24 experiments x (1 first + 1 same + 1 reordered + 8 reruns) for each model; free cutoffs, neutral, Astra: 16 x (3 + 6 if there is a finding); menu, Astra: 16 x (3 + 6); fresh files without an effect: 136 + 22.

**Rules.** A run that never calls Python has not seen the data and is invalid; it is repeated once. Commands are scanned for reads outside the two files; none of the 902 recorded runs was flagged. (The scan covers the attempt whose answer was kept.)

## Deviations

1. In 62 of 140 first-stage runs Luna said that it could not open the file and never called Python. "Repeat once" became "at most five attempts" for first runs (one, and one more pass of the runner with up to four) and at most four for reruns. The runner repeats a run when the answer has estimate 0 and p-value 1, which is what a run without data returns; whether Python was called is checked afterwards from the command log. Six invalid reruns therefore stopped after one or two attempts, because they returned another number without having called Python. The black box is the model with its attempts.
2. The complete test (32 more reruns wherever Astra returned at least 4 times in 8) was added after the first stage and before any rerun result or tilt was looked at. The rule uses only which proposals were kept.
3. Four Luna runs that called Python but reported that they could not read the data were counted as valid. One Luna answer has three conditions although the prompt allows two.
4. Nine valid Luna answers are placeholders with estimate 0 (of06.same0, of15.shuf0, zs05.first, zs11.first; these are the four of item 3) or have a direction that contradicts the sign of their own estimate (of00.first, of01.rep7, of10.rep6, zs30.first, zs31.first). Without them its return rate is .044 (87 reruns) instead of .062. `analyse.py` finds them by this rule. (An earlier version of this list said ten.)
5. The program search (`grid_search.py`) was added later. It draws new experiments from the same design and uses no agents.
6. A comparison of the p-values that Astra itself reported on 8,000 and 1,000 rows was not planned and is not used in the paper.

## Planned but not reported in the paper, or only in part

- Return rate of a mechanical searcher (largest |t| over the rounded grid, or over the menu) on the same rerun files: .19 for Astra's experiments with free cutoffs (agent .07), .25 with the menu (agent .21), .24 for Luna's experiments (agent .06), .25 in the four experiments with the neutral prompt (agent .04).
- Share of first findings with a naive p < .05 in experiments without an effect: Astra, free cutoffs .50 (n = 12); Astra, menu .75 (n = 8); Luna .73 (n = 11).
- Menu: the answer is the question with the largest |t| in .75 of 16 experiments.
- Reported estimate within 2 percent of ours: .83 for Astra with free cutoffs (n = 24), 1.00 in the other arms.
- Return rate without rounding the cutoffs: .07 for Astra (.07 with rounding), .05 for Luna (.06).
- Median cost of a first-stage run: Astra 27 seconds, about 19,000 new input tokens and 700 output tokens; Luna 20 seconds, about 4,000 and 950.
