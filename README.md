# Open Quantum Problem 41 — a complete Lean 4 proof

A machine-checked Lean 4 proof, with no `sorry`, of the rank inequality of
[Open Quantum Problem 41](https://oqp.iqoqi.oeaw.ac.at/all-rank-inequalities-for-reduced-states-of-quadripartite-quantum-states)
(IQOQI Vienna, *All rank inequalities for reduced states of quadripartite quantum states*):

> For every finite-dimensional tripartite density matrix ρ_ABC,
> **r(ρ_AB) ≤ r(ρ_AC) · r(ρ_BC)**, where r is the rank of a reduced state;
> equivalently, for the 0-Rényi entropy S₀(ρ) = log rank ρ, **S₀(AB) ≤ S₀(AC) + S₀(BC)**.

Author: **K. Rahim Taylor** ([@KashtanRusgib](https://github.com/KashtanRusgib)), written with Claude Code (model `claude-opus-5-5`).

## What is proved

File [`OpenQuantumProblem41.lean`](OpenQuantumProblem41.lean), namespace `OpenQuantumProblem41`:

| Theorem | Statement |
|---|---|
| `open_quantum_problem_41` | `(partialTraceA ρ).rank ≤ (partialTraceC ρ).rank * (partialTraceB ρ).rank` for every density matrix `ρ` |
| `open_quantum_problem_41_ab` | `(partialTraceC ρ).rank ≤ (partialTraceB ρ).rank * (partialTraceA ρ).rank` (the r(AB) form, by cyclic relabelling) |
| `open_quantum_problem_41_renyi0` | the 0-Rényi entropy form `S₀(AB) ≤ S₀(AC) + S₀(BC)` |
| `partialTranspose_rank_le` | the bipartite inequality `rank (M^{Γ_B}) ≤ Sr(M) · rank M` behind them |

All three main theorems depend only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`
(see [`verification/`](verification/)).

## How the proof goes

1. Partial traces, density matrices, the partial transpose and the operator Schmidt rank, defined from Mathlib's matrices.
2. The Gram-rank identity `rank (X Xᴴ) = rank X` and purification reduce the tripartite inequality to the bipartite
   matrix inequality `rank (M^{Γ_B}) ≤ Sr(M) · rank M` (the reduction of Cadney, Huber, Linden and Winter).
3. That inequality, which Song, Chen, Sun and Hu proved on paper, is proved here in full: strong induction on
   `Sr(M) + |A|`, invariance under invertible local maps and column compression, and a generic-scalar sweep over ℂ.

## Status of the problem

The mathematics was settled on paper by Song, Chen, Sun and Hu (see the references). What is new here is a
**complete formal proof**: every step is checked by Lean's kernel. A statement-only formalization of the problem is
proposed in [google-deepmind/formal-conjectures PR #3668](https://github.com/google-deepmind/formal-conjectures/pull/3668)
(issue [#3458](https://github.com/google-deepmind/formal-conjectures/issues/3458)).

## Check it yourself

Requires [elan](https://github.com/leanprover/elan) (it installs the pinned Lean, `v4.30.0-rc2`). About 5 GB for the Mathlib cache.

```bash
git clone https://github.com/KashtanRusgib/open-quantum-problem-41-lean
cd open-quantum-problem-41-lean
lake exe cache get        # prebuilt Mathlib at commit 26c4381a5076743fda14205120db86e9e4d6c01a
lake build                # compiles OpenQuantumProblem41.lean
lake env lean Audit.lean  # prints the axioms of the three main theorems
```

The same proof was also compiled inside the formal-conjectures repository (commit `fd5737c`, Lean 4.33.1, its pinned
Mathlib) in the house file layout: [`formal-conjectures-version/41.lean`](formal-conjectures-version/41.lean).
Checksums and both builds' axiom lines: [`verification/verification_record.json`](verification/verification_record.json).

## References

- Open Quantum Problems, Problem 41: <https://oqp.iqoqi.oeaw.ac.at/all-rank-inequalities-for-reduced-states-of-quadripartite-quantum-states>
- J. Cadney, M. Huber, N. Linden, A. Winter, *Inequalities for the ranks of multipartite quantum states*, [arXiv:1308.0539](https://arxiv.org/abs/1308.0539).
- Z. Song, L. Chen, Y. Sun, M. Hu, *A complete picture of the four-party linear inequalities in terms of the 0-entropy*, [arXiv:2105.07679](https://arxiv.org/abs/2105.07679).

## License

Apache License 2.0 (as formal-conjectures), see [LICENSE](LICENSE).
