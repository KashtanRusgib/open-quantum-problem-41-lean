/-
Copyright 2026 K. Rahim Taylor.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import OpenQuantumProblem41.Proof

@[expose] public section

/-! The advertised statements of `Challenge.lean`, each closed by the development in `OpenQuantumProblem41.Proof`. -/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem41

/-- **Unconditional Partial-Transpose Rank Inequality:**
`rank (M^{Γ_B}) ≤ Sr(M) * rank M` for every finite-dimensional bipartite complex matrix `M`. -/
theorem partialTranspose_rank_le {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (M : Matrix (A × B) (C × D) ℂ) :
    (partialTransposeB M).rank ≤ schmidtRank M * M.rank :=
  partialTranspose_rank_le_dev M

/-- **Open Quantum Problem #41 (Unconditional, `r_BC ≤ r_AB * r_AC`):**
Every tripartite density matrix `ρ_ABC` satisfies `r(ρ_BC) ≤ r(ρ_AB) * r(ρ_AC)`. -/
theorem open_quantum_problem_41 {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ) :
    (partialTraceA ρ).rank ≤ (partialTraceC ρ).rank * (partialTraceB ρ).rank :=
  oqp41_dev ρ hρ

/-- **Open Quantum Problem #41 (Canonical Statement, `r_AB ≤ r_AC * r_BC`):**
Obtained by cyclic permutation of subsystems `(A, B, C) ↦ (C, A, B)`. -/
theorem open_quantum_problem_41_ab {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ) :
    (partialTraceC ρ).rank ≤ (partialTraceB ρ).rank * (partialTraceA ρ).rank :=
  oqp41_ab_dev ρ hρ

/-- **0-Rényi Entropy Subadditivity (`S_0(AB) ≤ S_0(AC) + S_0(BC)`):** -/
theorem open_quantum_problem_41_renyi0 {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ)
    (hAB : 0 < (partialTraceC ρ).rank)
    (hAC : 0 < (partialTraceB ρ).rank)
    (hBC : 0 < (partialTraceA ρ).rank) :
    Real.log (partialTraceC ρ).rank ≤
      Real.log (partialTraceB ρ).rank + Real.log (partialTraceA ρ).rank :=
  oqp41_renyi0_dev ρ hρ hAB hAC hBC

end OpenQuantumProblem41
