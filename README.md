# Two Individually Continuum-Neutral Principles Determine the Continuum

[Serafim Batzoglou](https://orcid.org/0009-0009-1513-8452) · 26 December 2026

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Main theorems in Lean](PaperII/Final.lean#L73) · [Verification guide](VERIFICATION.md) · [Audit and replay](REPLAY.txt)

The proper forcing axiom (PFA) implies that there are exactly ℵ₂ real numbers.
How many consequences of PFA do we need to recover this conclusion if each
one, on its own, leaves every possible size of the continuum open?

**Two suffice.** We give two fixed Π₂ sentences *P* and *Q* over
(H(ω₂), ∈, ω₁). ZFC proves

> PFA ⟹ (*P* ∧ *Q*) ⟹ 2<sup>ℵ₀</sup> = ℵ₂.

From one ground universe with a strongly inaccessible limit of measurable
cardinals, we can force either sentence separately with the continuum at
any possible position in the aleph sequence. We can also force the two
together. For example, there are extensions with *P* and ℵ₁ reals, with
*P* and ℵ₃ reals, and likewise for *Q*. In any extension where both
sentences hold, there must be exactly ℵ₂ reals.

## What the statements say

* **Theorem A** fixes the index η in the *final* aleph sequence. Every
  positive successor and every ordinal of uncountable cofinality is available.
  Some larger ground cardinals may collapse.
* **Theorem B** fixes the *ground cardinal* λ. The permitted targets are
  ℵ₁ and all λ ≥ θ satisfying λ<sup>ℵ₀</sup> = λ, where θ is the inaccessible cardinal.
  The construction preserves all cardinals at least θ and the cofinality
  of every ordinal whose ground cofinality is at least θ.
* **Theorem C** answers Moore’s Problem 14.4 using a simpler pair Φ, Ψ.
  Here Φ already rules out the continuum hypothesis. The two sentences
  separately allow every possible index from 2 onward, and together imply
  exactly ℵ₂ reals.

In each construction θ becomes ω₂ and ω₁ is preserved. A strongly
inaccessible θ suffices throughout except in our construction of *P* with
the continuum hypothesis, where we also assume that θ is a limit of
measurable cardinals. We make no claim that these hypotheses are necessary.

## Where to start

[The two formulas](PaperII/Fixed.lean#L13) are chosen before the ground
cardinal or target. [`explicitModels`](PaperII/Final.lean#L73) gives the
implications and forcing witnesses for Theorems A and B.
[`branchModels`](PaperII/Final.lean#L145) gives Theorem C.

Lean verifies these statements using ordinary satisfaction and Boolean-valued
models of set theory. The [guide](VERIFICATION.md) explains the scope of
the formalization and how to reproduce the checks. This repository uses
[Paper I](https://github.com/SerafimBatzoglou/continuum-coding/tree/fcb0229ae4984e61b88bc7a739fe6cb58d357662)
at a fixed revision as a Lake dependency.

## Manuscript

Section 13 links to [proof revision 3484af06037d](https://github.com/SerafimBatzoglou/continuum-neutrality/tree/3484af06037d24fc8c985d366beb6a3044d786fb).
The [LaTeX file](paper/main.tex) includes the figures and bibliography.
With a current TeX Live installation, run `pdflatex main.tex` three times
inside `paper/`. [Checksums](paper/SHA256SUMS) identify the published PDF
and source. Build timestamps can change the PDF checksum.

## Credit and license

Serafim Batzoglou directed the investigation. GPT 6.3 Astra in OpenAI Codex
developed the mathematical arguments, assisted with the literature search,
wrote the Lean proofs and drafted the manuscript. No independent human
verification is claimed.

The code is licensed under Apache 2.0. The manuscript and documentation
are licensed under CC BY 4.0. See [licensing and attribution](LICENSE.md)
and [citation metadata](CITATION.cff).
