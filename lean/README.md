# F12 Lean formalization

The main theorem is `F12.counterexample` in [F12/Main.lean](F12/Main.lean). Its [standalone statement](ComparatorChallenges/F12.lean) specifies the operational hypotheses and the failed quantum representation. [Scope and theorem map](docs/F12.md) connects the Lean declarations to the manuscript.

## Reproduce

Use Linux with Elan and Bubblewrap available. From this directory, run

```sh
lake exe cache get
lake build F12 ComparatorChallenges.F12 ComparatorChallenges.F12Nonembedding
lake comparator --config ComparatorChallenges/F12.json
lake comparator --config ComparatorChallenges/F12Nonembedding.json
```

The project pins Lean 4.36.0 and a specific mathlib revision in the committed toolchain and manifest. Lake's built-in Comparator checks the independently elaborated statements against the solution and checks the proof dependencies against each configuration's axiom whitelist. The single `sorry` in each challenge file marks the statement for the checker. The proof library imports neither challenge.

The separate Section 7 challenge allows checking the four-state obstruction without building the later geometric and dynamical results. The commands above run local checks. Physics Commons maintains a separate problem-specific checker for PC-289. See the [Physics Commons problem page](https://openrsi.foundation/openrsi-physics/#commons/p/PC-289).

Both configurations passed the sandboxed Comparator. The [verification output](verification.txt) records the build, kernel verdicts and axiom dependencies.

The layout follows the [OpenAI Lean collection](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean). This project uses the built-in Comparator CLI from the pinned Lean release. The published OpenAI example used the standalone Comparator CLI.

## Physics Commons submission format

The written PC-289 problem asks for a proof or a counterexample. Its registered checker uses Lean 4.35.0 and accepts one file, `submission/Solution.lean`, proving the affirmative theorem `quantumEmbedding_of_reversibleCorrelation`. Its statement concerns state maps and reversible dynamics. The role of effects in the manuscript is explained in the [theorem map](docs/F12.md). An approved Hugging Face account can download the [official PC-289 task directory](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9/tasks/PC-000289).

Physics Commons requests the files consumed by that checker in `submission/`, its full output in `check_output.txt`, a work log and a README. The solution form requests the checker verdict, public materials, sources, tools and contributor details. The local results in this repository document the independent formalization. See the [submission instructions](https://github.com/OpenRSI-Foundation/physics-commons/blob/main/join.txt) and [official form](https://github.com/OpenRSI-Foundation/physics-commons/blob/main/.github/ISSUE_TEMPLATE/submit-solution.yml).
