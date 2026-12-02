# Open Quantum Problem 41 — a complete Lean 4 proof

A machine-checked Lean 4 proof, with no `sorry`, of the rank inequality of
[Open Quantum Problem 41](https://oqp.iqoqi.oeaw.ac.at/all-rank-inequalities-for-reduced-states-of-quadripartite-quantum-states)
(IQOQI Vienna, *All rank inequalities for reduced states of quadripartite quantum states*):

> For every finite-dimensional tripartite density matrix ρ_ABC,
> **r(ρ_AB) ≤ r(ρ_AC) · r(ρ_BC)**, where r is the rank of a reduced state;
> equivalently, for the 0-Rényi entropy S₀(ρ) = log rank ρ, **S₀(AB) ≤ S₀(AC) + S₀(BC)**.

Author: **K. Rahim Taylor** ([@KashtanRusgib](https://github.com/KashtanRusgib)), written with Claude Code (model `claude-opus-5-5`).

## What is proved

The advertised statements are in [`Challenge.lean`](Challenge.lean) (definitions and statements only, the surface to
audit); [`Solution.lean`](Solution.lean) proves each of them from the development in
[`OpenQuantumProblem41/Proof.lean`](OpenQuantumProblem41/Proof.lean). [`comparator.json`](comparator.json) names the
four theorems and the seven definitions that `lake comparator` checks between the two.

| Theorem | Statement |
|---|---|
| `open_quantum_problem_41_ab` | `(partialTraceC ρ).rank ≤ (partialTraceB ρ).rank * (partialTraceA ρ).rank`: r(AB) ≤ r(AC)·r(BC), the problem's labelling |
| `open_quantum_problem_41` | `(partialTraceA ρ).rank ≤ (partialTraceC ρ).rank * (partialTraceB ρ).rank`: the same inequality, subsystems relabelled |
| `open_quantum_problem_41_renyi0` | the 0-Rényi entropy form `S₀(AB) ≤ S₀(AC) + S₀(BC)` |
| `partialTranspose_rank_le` | the bipartite inequality `rank (M^{Γ_B}) ≤ Sr(M) · rank M` behind them |

The permitted axioms are only Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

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

Requires [elan](https://github.com/leanprover/elan) (it installs the pinned Lean, `v4.35.0-rc2`) and several GB for the
Mathlib cache.

```bash
git clone https://github.com/KashtanRusgib/open-quantum-problem-41-lean
cd open-quantum-problem-41-lean
lake exe cache get                 # prebuilt Mathlib v4.35.0-rc2
lake build                         # the development, Challenge and Solution
./scripts/verify-comparator.sh     # lake comparator: same statements, permitted axioms only
```

The layout follows the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate); CI builds it and runs
the comparator on every push. Earlier checks of the same proof: Lean 4.30.0-rc2 with Mathlib `26c4381a` (commit
[`9cf84b1`](https://github.com/KashtanRusgib/open-quantum-problem-41-lean/tree/9cf84b1) of this repository) and inside
google-deepmind/formal-conjectures at `fd5737c` with Lean 4.33.1
([`formal-conjectures-version/41.lean`](formal-conjectures-version/41.lean),
[`verification/`](verification/)).

## References

- Open Quantum Problems, Problem 41: <https://oqp.iqoqi.oeaw.ac.at/all-rank-inequalities-for-reduced-states-of-quadripartite-quantum-states>
- J. Cadney, M. Huber, N. Linden, A. Winter, *Inequalities for the ranks of multipartite quantum states*, [arXiv:1308.0539](https://arxiv.org/abs/1308.0539).
- Z. Song, L. Chen, Y. Sun, M. Hu, *A complete picture of the four-party linear inequalities in terms of the 0-entropy*, [arXiv:2105.07679](https://arxiv.org/abs/2105.07679).

## License

Apache License 2.0 (as formal-conjectures), see [LICENSE](LICENSE).
