# Divergence of the harmonic series

**Statement.** 1 + 1/2 + 1/3 + … diverges.

**Source.** Wikipedia, "Harmonic series (mathematics)"; Freek Wiedijk, *Formalizing 100 Theorems*, item 34.

**Status.** verified, Tier 1. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/HarmonicSeriesDiverges/A.lean`](Theorems/HarmonicSeriesDiverges/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/HarmonicSeriesDiverges/B.lean`](Theorems/HarmonicSeriesDiverges/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/HarmonicSeriesDiverges/Equiv.lean`](Theorems/HarmonicSeriesDiverges/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/HarmonicSeriesDiverges/Proof.lean`](Theorems/HarmonicSeriesDiverges/Proof.lean) | The proof of the theorem |
| [`data/tasks/HarmonicSeriesDiverges.json`](data/tasks/HarmonicSeriesDiverges.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Did not cite Real.tendsto_sum_range_one_div_nat_succ_atTop. If partial sums converged to L then H(2n)-H(n) -> 0, but each block of n terms 1/k (n<k<=2n) is >= n*(1/(2n)) = 1/2.

Mathlib lemmas used: `Finset.sum_Ioc_consecutive`, `Finset.card_nsmul_le_sum`, `one_div_le_one_div_of_le`, `Metric.tendsto_nhds`, `Filter.Tendsto.sub`, `Filter.tendsto_id.const_mul_atTop'`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
