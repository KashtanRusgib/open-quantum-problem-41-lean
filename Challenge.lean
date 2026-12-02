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

public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Open Quantum Problem 41: the rank inequality for reduced states of tripartite quantum states

Advertised statements (the small surface to audit). Problem 41 of the IQOQI Vienna Open Quantum Problems list
(<https://oqp.iqoqi.oeaw.ac.at/all-rank-inequalities-for-reduced-states-of-quadripartite-quantum-states>)
asks, for a tripartite density matrix `ρ_ABC` with marginal ranks `r_AB = rank (Tr_C ρ)` etc., to prove or refute
`r_AB ≤ r_AC * r_BC`; equivalently, with the 0-Rényi entropy `S₀(ρ) = log rank ρ`, `S₀(AB) ≤ S₀(AC) + S₀(BC)`.

Subsystems are arbitrary finite types; a density matrix is a positive semidefinite complex matrix of trace 1.
`open_quantum_problem_41_ab` is the inequality in the problem's labelling, `open_quantum_problem_41` the same
inequality for the labelling `r_BC ≤ r_AB * r_AC`, `open_quantum_problem_41_renyi0` the entropy form, and
`partialTranspose_rank_le` the bipartite inequality `rank (M^{Γ_B}) ≤ Sr(M) * rank M` behind them
(Cadney, Huber, Linden, Winter, arXiv:1308.0539; Song, Chen, Sun, Hu, arXiv:2105.07679).
-/

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem41

noncomputable section

section Definitions

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Partial trace over subsystem C of a tripartite operator on `A × B × C`. -/
def partialTraceC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun ab ab' => ∑ c : C, ρ (ab.1, ab.2, c) (ab'.1, ab'.2, c)

/-- Partial trace over subsystem B of a tripartite operator on `A × B × C`. -/
def partialTraceB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × C) (A × C) ℂ :=
  fun ac ac' => ∑ b : B, ρ (ac.1, b, ac.2) (ac'.1, b, ac'.2)

/-- Partial trace over subsystem A of a tripartite operator on `A × B × C`. -/
def partialTraceA (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (B × C) (B × C) ℂ :=
  fun bc bc' => ∑ a : A, ρ (a, bc.1, bc.2) (a, bc'.1, bc'.2)

/-- A finite-dimensional complex density matrix (positive semidefinite, trace 1). -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial transpose on subsystem B of a bipartite matrix `M : (A × B) × (C × D)`. -/
def partialTransposeB (M : Matrix (A × B) (C × D) ℂ) : Matrix (A × D) (C × B) ℂ :=
  fun ad cb => M (ad.1, cb.2) (cb.1, ad.2)

/-- Realignment matrix whose rows are the vectorized `(A, C)`-indexed blocks `M_{a,c}`. -/
def realignAC (M : Matrix (A × B) (C × D) ℂ) : Matrix (A × C) (B × D) ℂ :=
  fun ac bd => M (ac.1, bd.1) (ac.2, bd.2)

/-- Operator Schmidt rank `Sr(M)`: dimension of the span of the blocks `M_{a,c}`. -/
def schmidtRank (M : Matrix (A × B) (C × D) ℂ) : ℕ :=
  (realignAC M).rank

end Definitions

/-- **Unconditional Partial-Transpose Rank Inequality:**
`rank (M^{Γ_B}) ≤ Sr(M) * rank M` for every finite-dimensional bipartite complex matrix `M`. -/
theorem partialTranspose_rank_le {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (M : Matrix (A × B) (C × D) ℂ) :
    (partialTransposeB M).rank ≤ schmidtRank M * M.rank :=
  sorry

/-- **Open Quantum Problem #41 (Unconditional, `r_BC ≤ r_AB * r_AC`):**
Every tripartite density matrix `ρ_ABC` satisfies `r(ρ_BC) ≤ r(ρ_AB) * r(ρ_AC)`. -/
theorem open_quantum_problem_41 {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ) :
    (partialTraceA ρ).rank ≤ (partialTraceC ρ).rank * (partialTraceB ρ).rank :=
  sorry

/-- **Open Quantum Problem #41 (Canonical Statement, `r_AB ≤ r_AC * r_BC`):**
Obtained by cyclic permutation of subsystems `(A, B, C) ↦ (C, A, B)`. -/
theorem open_quantum_problem_41_ab {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ) :
    (partialTraceC ρ).rank ≤ (partialTraceB ρ).rank * (partialTraceA ρ).rank :=
  sorry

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
  sorry

end

end OpenQuantumProblem41
