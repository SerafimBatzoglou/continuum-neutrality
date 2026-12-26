# Verifying the proofs

[PaperII.Final](PaperII/Final.lean) is the top of the proof. Its two main
statements are [`explicitModels`](PaperII/Final.lean#L73) for Theorems A and B
and [`branchModels`](PaperII/Final.lean#L145) for Theorem C. [REPLAY.txt](REPLAY.txt)
records the statements, their axiom reports and the result of a fresh kernel
replay. Readers can inspect these without installing Lean.

## Reproduce the checks

Use Git, [elan](https://github.com/leanprover/elan), and Python 3.9 or newer.
Run the commands from a clean checkout. The toolchain file selects Lean 4.36.0. Keep the committed
Lake manifest so that the versions of the dependencies stay fixed.

```sh
git clone https://github.com/SerafimBatzoglou/continuum-neutrality.git
cd continuum-neutrality
lake exe cache get
python3 verify.py --sources-only
```

Choose one of the following checks.

### Clean verification with fresh kernel replay

```sh
python3 verify.py --jobs 4
```

The script checks the dependency revisions and the SHA-256 hashes of all
1,601 inputs. It compiles the 1,600 proof modules and the separate audit
to an empty temporary directory. Its import path includes the toolchain
and external library builds, including mathlib. It excludes the build
directories of both this project and Paper I. The script compares the
imported project modules with the source list, checks the axiom reports,
runs `leanchecker --fresh --verbose PaperII.Final`, then checks the source
hashes again. Reduce `--jobs` on machines with limited memory.

### Lake build and declaration audit

```sh
lake build
python3 verify.py --audit-only
```

This option uses Lake’s normal build cache and reruns the audit. It omits
the fresh kernel replay. Some imports generate linter and module-system
warnings with this toolchain.

## What the audit checks

[AuditPaperII.lean](AuditPaperII.lean) visits every declaration in every
imported project module, including definitions outside the dependency
chains of the main theorems. An axiom outside `propext`, `Classical.choice`
and `Quot.sound` fails the audit. Look for the line

```text
Audited 38896 declarations in 1600 modules.
```

The audit also prints the definitions of the main predicates, checks
16 theorem types and reports the axioms for each. The script compares
the module names in the audit with the source closure. The count excludes
the toolchain, mathlib and other general-purpose library modules.

[SOURCES.sha256](SOURCES.sha256) records the 235 modules under `Moore`,
225 under `Neutral`, 338 under `PaperII`, the separate audit, and 802
modules drawn from the [fixed revision of Paper I](https://github.com/SerafimBatzoglou/continuum-coding/tree/fcb0229ae4984e61b88bc7a739fe6cb58d357662).
These last modules include the adapted Flypitch sources. Lake retrieves
them under `.lake/packages/continuum_aleph3`. The [manifest](lake-manifest.json)
pins mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## From the statements to the proofs

[Syntax](Moore/Language.lean) and [positive connectives](Neutral/Logic.lean)
give the language of the [fixed pair](PaperII/Fixed.lean).
[`actualH`](PaperII/Actual.lean#L25) identifies ordinary satisfaction over
(H(ω₂), ∈, ω₁) with the relativized formula.
[`atH`](PaperII/Actual.lean#L53) proves both implications.
The [PFA formulation](Moore/SmallPFA.lean#L25) uses coded properness and
dense sets below a given condition. Section 13 of the paper explains how
ordinary PFA supplies this formulation by taking traces of countable
elementary models.

For a strongly inaccessible θ, the five constructions are as follows.
The last two rows assume λ > θ and λ<sup>ℵ₀</sup> = λ.

| Ground target | Sentence | Proof |
| --- | --- | --- |
| ℵ₁ | *P* | [`smallP`](PaperII/SmallP.lean#L72) |
| ℵ₁ | *Q* | [`smallQ`](PaperII/SmallQ.lean#L48) |
| θ | *P* and *Q* on the same order | [`HighPath.joint_model`](PaperII/HighPathJoint.lean#L110) |
| λ | *P* | [`HighRandom.above`](PaperII/HighRandomFinal.lean#L13) |
| λ | *Q* | [`HighSecond.above`](PaperII/HighSecond.lean#L25) |

Only the first row also assumes that the measurables are unbounded in θ.
[`Product.at_index`](PaperII/ProductIndex.lean#L100) handles prescribed
final indices above 2. The [branch proofs](PaperII/Final.lean#L113)
establish the simpler pair directly, before forming the disjunctions
used in *P* and *Q*.

Read [`Witness` and the three model predicates](PaperII/Final.lean#L30)
to see exactly what is forced. The Boolean algebra is nontrivial.
Flypitch’s ZFC axioms, the relativized sentence and the specified value
of the continuum have Boolean value one. The proof tracks ω₁, θ and the
target cardinal. `PositionModel` also certifies the target’s index in the
internal aleph sequence. `CardinalModel` specifies the ground cardinal
and retention properties. `JointModel` gives both witnesses for one order.

## Scope

Lean proves the semantic implications and constructs the Boolean-valued
models within Lean’s metatheory. Neither main statement assumes a forcing
construction or a preservation theorem. Section 13 discusses differences
between the written arguments and the formal proofs. The passage to generic
extensions uses the forcing theorem externally. Syntactic derivations in
object ZFC and the separate supercompact-to-PFA deduction in Corollary 1.1
are outside the formalization.
