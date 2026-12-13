# Verifying the main theorem

[Overview](README.md) · [Independent statement](formal/Problem.lean#L129) · [Expanded statements](formal/Statement.lean) · [Proof source](formal/MoussuProof.lean)

## Build the Lean files

Use [elan](https://lean-lang.org/install/) and run the commands below from the repository root. The [toolchain](lean-toolchain) selects Lean 4.36.0. The [Lake manifest](lake-manifest.json) pins mathlib to [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and records the revisions of its dependencies.

```sh
lake exe cache get
lake build MainProof
```

The core has four source files. [Problem](formal/Problem.lean) and [MoussuProof](formal/MoussuProof.lean) import only mathlib. [Statement](formal/Statement.lean) imports MoussuProof. [Answer](formal/Answer.lean) imports Problem and Statement and proves the independently stated claim.

To print the axiom dependencies again after building, run

```sh
lake env lean -R formal formal/Answer.lean
lake env lean -R formal formal/Statement.lean
```

The expected list for `Answer.solution` is `[propext, Classical.choice, Quot.sound]`. The two literature premises occur **in the type of the theorem**. Read [the implication](formal/Problem.lean#L129) together with the [recorded output](records/Answer.txt).

## Read the proof

The [paper](paper/nonoscillation.tex) presents the argument in 13 sections. The main [Lean file](formal/MoussuProof.lean) contains the combined proof in dependency order. Search for the section names below, each prefixed by `section File_`. Line numbers refer to this snapshot.

| Paper | Argument | Lean sections and starting lines |
| --- | --- | --- |
| [§1](paper/nonoscillation.tex#L25) | Local form and real structure | `RealInputs` 1222, `LocalStatement` 22737 |
| [§2](paper/nonoscillation.tex#L97) | Regularity, dimension and logarithmic derivatives | `ReducedSmooth` 3206, `MetricDimension` 16510, `LogRule` 11401 |
| [§3](paper/nonoscillation.tex#L205) | Minimal dimension and normal coordinates | `GraphMinimal` 10704, `GraphComplete` 17476 |
| [§4](paper/nonoscillation.tex#L316) | Comparison scales | `CutScale` 18039, `GraphCasesScale` 18163 |
| [§5](paper/nonoscillation.tex#L392) | Parameter estimates | `ParamDirections` 21108 |
| [§6](paper/nonoscillation.tex#L438) | Metric and equations of motion | `MetricBlocks` 12198, `MetricFlow` 14114 |
| [§7](paper/nonoscillation.tex#L562) | Reference values and crossings | `FiberReference` 8684, `FiberCutSign` 24733 |
| [§8](paper/nonoscillation.tex#L641)–[§9](paper/nonoscillation.tex#L685) | Variation, contact times and length | `FiberBlock` 7943, `FiberArea` 24353, `Comparison` 7484, `FiberProof` 25489 |
| [§10](paper/nonoscillation.tex#L800) | Choosing a comparison radius | `Generators` 4071, `Radii` 4264 |
| [§11](paper/nonoscillation.tex#L876) | Interior descent | `MetricDescent` 14016, `ActualCandidates` 22547 |
| [§12](paper/nonoscillation.tex#L995) | Excluding repeated excursions | `Glued` 19179, `RadialTransfer` 20146 |
| [§13](paper/nonoscillation.tex#L1108) | Zero radius and finite intersections | `ZeroCase` 20072, `RadialConclusion` 22624, `MoussuClosed` 26635 |

## Saved checks and scope

The four Lean sources are byte-for-byte copies of the files used in the original verification. On 13 December 2026, `lake build MainProof` rebuilt all four modules with Lean 4.36.0 in an empty project build directory. Lake used local copies of the nine dependencies at their pinned revisions. The build used `-t 0` and `-DwarningAsError=true`. The axiom reports for Answer and Statement matched the saved reports below.

All four modules also passed the following replay checks after the build.

```sh
lake env leanchecker -v Problem
lake env leanchecker -v MoussuProof
lake env leanchecker -v Statement
lake env leanchecker -v Answer
```

[Answer.txt](records/Answer.txt) and [Statement.txt](records/Statement.txt) contain the original axiom reports. [SHA256SUMS](records/SHA256SUMS) covers these two reports and the four source files. On systems with GNU Coreutils, run `sha256sum -c records/SHA256SUMS` at the repository root to compare the files. This command checks file integrity only.

In a separate verification run, Nanoda, lean4lean, con-leche, con-ron, leanchecker and leanchecker-paranoid accepted the same export of `Answer.solution` and the six theorems in [Statement.lean](formal/Statement.lean). Those checks concern one proof under the stated premises. The export and the full historical logs are outside this distribution. The two cited theorems and the correspondence between their published statements and the hypotheses in [Problem.lean](formal/Problem.lean#L55) remain matters for mathematical review.

## Typeset the preprint

Run XeLaTeX on [nonoscillation.tex](paper/nonoscillation.tex) in the [paper directory](paper) until the cross-references stabilize. Keep [reading.sty](paper/reading.sty) in the same directory.
