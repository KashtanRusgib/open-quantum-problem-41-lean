/-
Copyright 2026 The Formal Conjectures Authors.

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

public import FormalConjecturesUtil

/-!
# Open Quantum Problem 41: All rank inequalities for reduced states of quadripartite quantum states

**Problem:** Given any tripartite density matrix $\rho_{ABC}$, write
$r_{AB} = \operatorname{rank}(\operatorname{Tr}_C \rho_{ABC})$ for the rank of the corresponding marginal (and
similarly $r_{AC}$, $r_{BC}$). Prove or find a counterexample to
$$r_{AB} \le r_{AC}\, r_{BC},$$
equivalently, with the 0-Rényi entropy $S_0(\rho) = \log \operatorname{rank} \rho$,
$S_0(AB) \le S_0(AC) + S_0(BC)$.

Cadney, Huber, Linden and Winter reduced the inequality, through purification and the Gram-rank identity
$\operatorname{rank}(X X^\dagger) = \operatorname{rank} X$, to the bipartite matrix inequality
$\operatorname{rank}(M^{\Gamma_B}) \le \operatorname{Sr}(M) \cdot \operatorname{rank}(M)$ for every
$M \in \mathbb{C}^{(A \times B) \times (C \times D)}$, where $M^{\Gamma_B}$ is the partial transpose on $B$ and
$\operatorname{Sr}(M)$ the operator Schmidt rank. Song, Chen, Sun and Hu proved that bipartite inequality.

This file proves it in full: `partialTranspose_rank_le` is the bipartite inequality (strong induction on
$\operatorname{Sr}(M) + |A|$, using invariance under invertible local maps, a generic-scalar sweep over
$\mathbb{C}$, and column compression), and `open_quantum_problem_41_ab`, `open_quantum_problem_41` and
`open_quantum_problem_41_renyi0` are the tripartite statements. No `sorry`; the main theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.

*References:*
- Open Quantum Problems, Problem 41:
  <https://oqp.iqoqi.oeaw.ac.at/all-rank-inequalities-for-reduced-states-of-quadripartite-quantum-states>
- Formal Conjectures issue #3458:
  <https://github.com/google-deepmind/formal-conjectures/issues/3458>
- J. Cadney, M. Huber, N. Linden, and A. Winter,
  *Inequalities for the ranks of multipartite quantum states*,
  [arXiv:1308.0539](https://arxiv.org/abs/1308.0539).
- Z. Song, L. Chen, Y. Sun, and M. Hu,
  *A complete picture of the four-party linear inequalities in terms of the 0-entropy*,
  [arXiv:2105.07679](https://arxiv.org/abs/2105.07679).
-/

@[expose] public section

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

/-- Vectorized `(a, c)`-block of a bipartite matrix `M`, as a vector in `B × D → ℂ`. -/
def blockVec {A B C D : Type*} (M : Matrix (A × B) (C × D) ℂ) (a : A) (c : C) : B × D → ℂ :=
  fun bd => M (a, bd.1) (c, bd.2)

/-- Dimension of the span of the blocks in block-column `c` of `M`. -/
def colBlockDim {A B C D : Type*} (M : Matrix (A × B) (C × D) ℂ) (c : C) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range (fun a : A => blockVec M a c)))

/-- Two bipartite matrices are locally equivalent iff `N = (U ⊗ₖ V) * M * (W ⊗ₖ X)`
for invertible matrices `U, V, W, X`. -/
def LocallyEquiv [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (M N : Matrix (A × B) (C × D) ℂ) : Prop :=
  ∃ (U : Matrix A A ℂ) (V : Matrix B B ℂ) (W : Matrix C C ℂ) (X : Matrix D D ℂ),
    IsUnit U ∧ IsUnit V ∧ IsUnit W ∧ IsUnit X ∧
    N = (U ⊗ₖ V) * M * (W ⊗ₖ X)

/-- Three bipartite flattenings of a 4-index pure-state amplitude tensor `Ψ`. -/
def flattenAB (Ψ : Matrix (A × B × C) D ℂ) : Matrix (A × B) (C × D) ℂ :=
  fun ab cd => Ψ (ab.1, ab.2, cd.1) cd.2

def flattenAC (Ψ : Matrix (A × B × C) D ℂ) : Matrix (A × C) (B × D) ℂ :=
  fun ac bd => Ψ (ac.1, bd.1, ac.2) bd.2

def flattenBC (Ψ : Matrix (A × B × C) D ℂ) : Matrix (B × C) (A × D) ℂ :=
  fun bc ad => Ψ (ad.1, bc.1, bc.2) ad.2

end Definitions

/-! ### Part 1: Gram-Rank Identity and Purification Bridge -/

section PurificationReduction

/-- Over `ℂ`, `ker (X * Xᴴ) = ker Xᴴ` because `vᴴ X Xᴴ v = ‖Xᴴ v‖² = 0`. -/
@[category API, AMS 15 81]
theorem ker_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) :
    LinearMap.ker (X * Xᴴ).mulVecLin = LinearMap.ker Xᴴ.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h
    have hdot : star v ⬝ᵥ ((X * Xᴴ) *ᵥ v) = 0 := by rw [h, dotProduct_zero]
    have hnorm : ∑ j : n, star ((Xᴴ *ᵥ v) j) * (Xᴴ *ᵥ v) j = 0 := by
      have hrewrite : star v ⬝ᵥ (X *ᵥ (Xᴴ *ᵥ v)) = (star v ᵥ* X) ⬝ᵥ (Xᴴ *ᵥ v) :=
        dotProduct_mulVec (star v) X (Xᴴ *ᵥ v)
      have hstar : star v ᵥ* X = star (Xᴴ *ᵥ v) := by
        ext j
        simp [vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm]
      rw [mulVec_mulVec] at hrewrite
      rw [hrewrite, hstar] at hdot
      exact hdot
    ext j
    have hre : ∑ k : n, ((star ((Xᴴ *ᵥ v) k) * (Xᴴ *ᵥ v) k).re) = 0 := by
      simpa using congrArg Complex.re hnorm
    have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ (star ((Xᴴ *ᵥ v) k) * (Xᴴ *ᵥ v) k).re := by
      intro k _
      simp [Complex.mul_re, mul_self_nonneg, add_nonneg]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre j (Finset.mem_univ j)
    have hsq : ((Xᴴ *ᵥ v) j).re * ((Xᴴ *ᵥ v) j).re +
        ((Xᴴ *ᵥ v) j).im * ((Xᴴ *ᵥ v) j).im = 0 := by
      simpa [Complex.mul_re] using hj
    apply Complex.ext
    · simp only [Pi.zero_apply, Complex.zero_re]
      nlinarith [mul_self_nonneg ((Xᴴ *ᵥ v) j).re, mul_self_nonneg ((Xᴴ *ᵥ v) j).im]
    · simp only [Pi.zero_apply, Complex.zero_im]
      nlinarith [mul_self_nonneg ((Xᴴ *ᵥ v) j).re, mul_self_nonneg ((Xᴴ *ᵥ v) j).im]
  · intro h
    rw [← mulVec_mulVec, h, mulVec_zero]

/-- Gram-rank identity: `rank (X * Xᴴ) = rank X` for every complex matrix `X`. -/
@[category API, AMS 15 81]
theorem rank_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) :
    (X * Xᴴ).rank = X.rank := by
  have hker := ker_mul_conjTranspose_self X
  have h1 := LinearMap.finrank_range_add_finrank_ker (X * Xᴴ).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Xᴴ.mulVecLin
  rw [hker] at h1
  have hrank_eq : (X * Xᴴ).rank = Xᴴ.rank := by
    unfold Matrix.rank
    omega
  rw [hrank_eq]
  exact Matrix.rank_conjTranspose X

/-- Exact algebraic factorization of the three reduced density matrices of `Ψ * Ψᴴ`. -/
@[category API, AMS 15 81]
theorem partialTraceC_mul_conjTranspose {A B C D : Type*} [Fintype C] [Fintype D]
    (Ψ : Matrix (A × B × C) D ℂ) :
    partialTraceC (Ψ * Ψᴴ) = flattenAB Ψ * (flattenAB Ψ)ᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceC, mul_apply, conjTranspose_apply, flattenAB]
  rw [Fintype.sum_prod_type]

@[category API, AMS 15 81]
theorem partialTraceB_mul_conjTranspose {A B C D : Type*} [Fintype B] [Fintype D]
    (Ψ : Matrix (A × B × C) D ℂ) :
    partialTraceB (Ψ * Ψᴴ) = flattenAC Ψ * (flattenAC Ψ)ᴴ := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  simp only [partialTraceB, mul_apply, conjTranspose_apply, flattenAC]
  rw [Fintype.sum_prod_type]

@[category API, AMS 15 81]
theorem partialTraceA_mul_conjTranspose {A B C D : Type*} [Fintype A] [Fintype D]
    (Ψ : Matrix (A × B × C) D ℂ) :
    partialTraceA (Ψ * Ψᴴ) = flattenBC Ψ * (flattenBC Ψ)ᴴ := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [partialTraceA, mul_apply, conjTranspose_apply, flattenBC]
  rw [Fintype.sum_prod_type]

/-- Reindexing rows and columns does not increase matrix rank. -/
@[category API, AMS 15 81]
theorem rank_submatrix_le {m m' n n' : Type*}
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  let P : Matrix m' m ℂ := fun i j => if f i = j then 1 else 0
  let Q : Matrix n n' ℂ := fun i j => if i = g j then 1 else 0
  have h : A.submatrix f g = P * A * Q := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    simp [P, Q, ite_mul, mul_ite]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Permuting rows and columns by equivalences preserves matrix rank. -/
@[category API, AMS 15 81]
theorem rank_submatrix_equiv' {m m' n n' : Type*}
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    (A : Matrix m n ℂ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  apply le_antisymm (rank_submatrix_le A e₁ e₂)
  have hback : A = (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by
    ext i j; simp
  conv_lhs => rw [hback]
  exact rank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

/-- `flattenBC Ψ` is the transpose of `partialTransposeB (flattenAB Ψ)` up to
swapping the `B × C` indices, so they have identical matrix rank. -/
@[category API, AMS 15 81]
theorem rank_flattenBC_eq_rank_partialTransposeB {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (Ψ : Matrix (A × B × C) D ℂ) :
    (flattenBC Ψ).rank = (partialTransposeB (flattenAB Ψ)).rank := by
  have h : flattenBC Ψ =
      (partialTransposeB (flattenAB Ψ))ᵀ.submatrix (Equiv.prodComm B C) (Equiv.refl (A × D)) := by
    ext ⟨b, c⟩ ⟨a, d⟩
    rfl
  rw [h, rank_submatrix_equiv', Matrix.rank_transpose]

/-- Realignment of `flattenAB Ψ` is definitionally `flattenAC Ψ`. -/
@[category API, AMS 15 81]
theorem schmidtRank_flattenAB {A B C D : Type*} [Fintype B] [Fintype D]
    (Ψ : Matrix (A × B × C) D ℂ) :
    schmidtRank (flattenAB Ψ) = (flattenAC Ψ).rank :=
  rfl

/-- Purification: every positive semidefinite complex matrix factors as `Ψ * Ψᴴ`
via unitary diagonalization (`Matrix.IsHermitian.spectral_theorem`). -/
@[category API, AMS 15 81]
theorem exists_purification {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ∃ Ψ : Matrix ι ι ℂ, ρ = Ψ * Ψᴴ := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (fun i => RCLike.ofReal (Real.sqrt (hH.eigenvalues i)))
  refine ⟨U * D, ?_⟩
  have hDD : D * Dᴴ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j
    simp only [D, mul_apply, conjTranspose_apply, diagonal_apply, Function.comp_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte, RCLike.star_def, RCLike.conj_ofReal]
      rw [← map_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg j)]
    · simp [hij, Ne.symm hij]
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  rw [hspec, ← hDD, Matrix.conjTranspose_mul]
  simp only [U, Matrix.mul_assoc]

/-- **Cadney–Huber–Linden–Winter Reduction:**
The tripartite density-matrix inequality `r_BC ≤ r_AB * r_AC` follows from the
pure bipartite partial-transpose inequality `rank (M^{Γ_B}) ≤ Sr(M) * rank M`. -/
@[category API, AMS 15 81]
theorem tripartite_rank_of_partialTranspose_bound {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (hPT : ∀ (M : Matrix (A × B) (C × (A × B × C)) ℂ),
      (partialTransposeB M).rank ≤ schmidtRank M * M.rank)
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : ρ.PosSemidef) :
    (partialTraceA ρ).rank ≤ (partialTraceC ρ).rank * (partialTraceB ρ).rank := by
  obtain ⟨Ψ, rfl⟩ := exists_purification hρ
  rw [partialTraceA_mul_conjTranspose, partialTraceB_mul_conjTranspose,
      partialTraceC_mul_conjTranspose,
      rank_mul_conjTranspose_self, rank_mul_conjTranspose_self,
      rank_mul_conjTranspose_self,
      rank_flattenBC_eq_rank_partialTransposeB,
      ← schmidtRank_flattenAB, mul_comm]
  exact hPT (flattenAB Ψ)

end PurificationReduction

/-! ### Part 2: Local-Equivalence & Column-Compression Invariance -/

section LocalEquivalence

/-- Multiplying on left and right by invertible matrices preserves `Matrix.rank`. -/
@[category API, AMS 15 81]
theorem rank_mul_left_right_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (P : Matrix m m ℂ) (M : Matrix m n ℂ) (Q : Matrix n n ℂ)
    (hP : IsUnit P) (hQ : IsUnit Q) :
    (P * M * Q).rank = M.rank := by
  have h1 : (P * M * Q).rank ≤ M.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  obtain ⟨uP, rfl⟩ := hP
  obtain ⟨uQ, rfl⟩ := hQ
  have h2 : M.rank ≤ ((uP : Matrix m m ℂ) * M * (uQ : Matrix n n ℂ)).rank := by
    have hinv : M = (↑uP⁻¹ : Matrix m m ℂ) * ((uP : Matrix m m ℂ) * M * (uQ : Matrix n n ℂ)) *
        (↑uQ⁻¹ : Matrix n n ℂ) := by
      simp [Matrix.mul_assoc]
    conv_lhs => rw [hinv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm h1 h2

/-- Multiplying on the right by a two-sided invertible rectangular matrix preserves rank. -/
@[category API, AMS 15 81]
theorem rank_mul_right_inv {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n']
    [DecidableEq n]
    (M : Matrix m n ℂ) (Q : Matrix n n' ℂ) (Q' : Matrix n' n ℂ)
    (hQQ' : Q * Q' = 1) :
    (M * Q).rank = M.rank := by
  apply le_antisymm (Matrix.rank_mul_le_left M Q)
  have hback : M = (M * Q) * Q' := by rw [Matrix.mul_assoc, hQQ', Matrix.mul_one]
  conv_lhs => rw [hback]
  exact Matrix.rank_mul_le_left (M * Q) Q'

/-- Multiplying on the left by a two-sided invertible rectangular matrix preserves rank. -/
@[category API, AMS 15 81]
theorem rank_mul_left_inv {m m' n : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [DecidableEq m]
    (P : Matrix m' m ℂ) (P' : Matrix m m' ℂ) (M : Matrix m n ℂ)
    (hP'P : P' * P = 1) :
    (P * M).rank = M.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right P M)
  have hback : M = P' * (P * M) := by rw [← Matrix.mul_assoc, hP'P, Matrix.one_mul]
  conv_lhs => rw [hback]
  exact Matrix.rank_mul_le_right P' (P * M)

/-- Partial transpose commutes with local operations via transposing `V` and `X`. -/
@[category API, AMS 15 81]
theorem partialTransposeB_local_mul {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) (W : Matrix C C ℂ) (X : Matrix D D ℂ)
    (M : Matrix (A × B) (C × D) ℂ) :
    partialTransposeB ((U ⊗ₖ V) * M * (W ⊗ₖ X)) =
      (U ⊗ₖ Xᵀ) * partialTransposeB M * (W ⊗ₖ Vᵀ) := by
  ext ⟨a, d⟩ ⟨c, b⟩
  simp only [partialTransposeB, mul_apply, kroneckerMap_apply, transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun d' _ => by ring

/-- Realignment commutes with local operations via transposing `W` and `V`. -/
@[category API, AMS 15 81]
theorem realignAC_local_mul {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) (W : Matrix C C ℂ) (X : Matrix D D ℂ)
    (M : Matrix (A × B) (C × D) ℂ) :
    realignAC ((U ⊗ₖ V) * M * (W ⊗ₖ X)) =
      (U ⊗ₖ Wᵀ) * realignAC M * (Vᵀ ⊗ₖ X) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [realignAC, mul_apply, kroneckerMap_apply, transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext d'; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext d'; arg 2; ext a'; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext d'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun d' _ =>
    Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by ring

/-- Invertibility of a Kronecker product of invertible matrices. -/
@[category API, AMS 15 81]
theorem isUnit_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {P : Matrix m m ℂ} {Q : Matrix n n ℂ} (hP : IsUnit P) (hQ : IsUnit Q) :
    IsUnit (P ⊗ₖ Q) := by
  obtain ⟨uP, rfl⟩ := hP
  obtain ⟨uQ, rfl⟩ := hQ
  refine isUnit_iff_exists.mpr ⟨(↑uP⁻¹ : Matrix m m ℂ) ⊗ₖ (↑uQ⁻¹ : Matrix n n ℂ), ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul]; simp
  · rw [← Matrix.mul_kronecker_mul]; simp

@[category API, AMS 15 81]
theorem isUnit_transpose {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hP : IsUnit P) : IsUnit Pᵀ := by
  obtain ⟨uP, rfl⟩ := hP
  refine isUnit_iff_exists.mpr ⟨(↑uP⁻¹ : Matrix m m ℂ)ᵀ, ?_, ?_⟩
  · rw [← Matrix.transpose_mul]; simp
  · rw [← Matrix.transpose_mul]; simp

@[category API, AMS 15 81]
theorem locallyEquiv_refl {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (M : Matrix (A × B) (C × D) ℂ) : LocallyEquiv M M := by
  refine ⟨1, 1, 1, 1, isUnit_one, isUnit_one, isUnit_one, isUnit_one, ?_⟩
  simp [Matrix.one_kronecker_one]

@[category API, AMS 15 81]
theorem locallyEquiv_trans {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {M N P : Matrix (A × B) (C × D) ℂ}
    (h1 : LocallyEquiv M N) (h2 : LocallyEquiv N P) : LocallyEquiv M P := by
  rcases h1 with ⟨U₁, V₁, W₁, X₁, hU₁, hV₁, hW₁, hX₁, rfl⟩
  rcases h2 with ⟨U₂, V₂, W₂, X₂, hU₂, hV₂, hW₂, hX₂, rfl⟩
  refine ⟨U₂ * U₁, V₂ * V₁, W₁ * W₂, X₁ * X₂,
    hU₂.mul hU₁, hV₂.mul hV₁, hW₁.mul hW₂, hX₁.mul hX₂, ?_⟩
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc]

/-- Local equivalence preserves `rank`, `schmidtRank`, and `rank (partialTransposeB M)`. -/
@[category API, AMS 15 81]
theorem locallyEquiv_invariants {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {M N : Matrix (A × B) (C × D) ℂ} (h : LocallyEquiv M N) :
    N.rank = M.rank ∧
    schmidtRank N = schmidtRank M ∧
    (partialTransposeB N).rank = (partialTransposeB M).rank := by
  rcases h with ⟨U, V, W, X, hU, hV, hW, hX, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · exact rank_mul_left_right_isUnit (U ⊗ₖ V) M (W ⊗ₖ X)
      (isUnit_kronecker hU hV) (isUnit_kronecker hW hX)
  · unfold schmidtRank
    rw [realignAC_local_mul]
    exact rank_mul_left_right_isUnit (U ⊗ₖ Wᵀ) (realignAC M) (Vᵀ ⊗ₖ X)
      (isUnit_kronecker hU (isUnit_transpose hW))
      (isUnit_kronecker (isUnit_transpose hV) hX)
  · rw [partialTransposeB_local_mul]
    exact rank_mul_left_right_isUnit (U ⊗ₖ Xᵀ) (partialTransposeB M) (W ⊗ₖ Vᵀ)
      (isUnit_kronecker hU (isUnit_transpose hX))
      (isUnit_kronecker hW (isUnit_transpose hV))

/-- Right-multiplying subsystem `D` by a two-sided invertible rectangular `R : D × D'`
preserves `rank`, `schmidtRank`, and `rank (partialTransposeB M)`. -/
@[category API, AMS 15 81]
theorem right_colChange_invariants {A B C D D' : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype D']
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq D']
    (M : Matrix (A × B) (C × D) ℂ) (R : Matrix D D' ℂ) (R' : Matrix D' D ℂ)
    (hRR' : R * R' = 1) (hR'R : R' * R = 1) :
    let N : Matrix (A × B) (C × D') ℂ := M * ((1 : Matrix C C ℂ) ⊗ₖ R)
    N.rank = M.rank ∧
    schmidtRank N = schmidtRank M ∧
    (partialTransposeB N).rank = (partialTransposeB M).rank := by
  intro N
  have h1 : ((1 : Matrix C C ℂ) ⊗ₖ R) * ((1 : Matrix C C ℂ) ⊗ₖ R') = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hRR', Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix B B ℂ) ⊗ₖ R) * ((1 : Matrix B B ℂ) ⊗ₖ R') = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hRR', Matrix.one_kronecker_one]
  have h3 : ((1 : Matrix A A ℂ) ⊗ₖ R'ᵀ) * ((1 : Matrix A A ℂ) ⊗ₖ Rᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.transpose_mul, hRR',
      Matrix.transpose_one, Matrix.one_kronecker_one]
  have hrealign : realignAC N = realignAC M * ((1 : Matrix B B ℂ) ⊗ₖ R) := by
    ext ⟨a, c⟩ ⟨b, d'⟩
    simp only [N, realignAC, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hPT : partialTransposeB N = ((1 : Matrix A A ℂ) ⊗ₖ Rᵀ) * partialTransposeB M := by
    ext ⟨a, d'⟩ ⟨c, b⟩
    simp only [N, partialTransposeB, mul_apply, kroneckerMap_apply, transpose_apply,
      Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun d _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · exact rank_mul_right_inv M _ _ h1
  · unfold schmidtRank
    rw [hrealign]
    exact rank_mul_right_inv (realignAC M) _ _ h2
  · rw [hPT]
    exact rank_mul_left_inv _ _ (partialTransposeB M) h3

/-- Base case: `Sr(M) = 0` forces `M = 0`, so the inequality holds trivially. -/
@[category API, AMS 15 81]
theorem partialTranspose_bound_of_sr_zero {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq B] [DecidableEq D]
    (M : Matrix (A × B) (C × D) ℂ)
    (h0 : schmidtRank M = 0) :
    (partialTransposeB M).rank ≤ schmidtRank M * M.rank := by
  have hrange : LinearMap.range (realignAC M).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp h0
  have hrealign : realignAC M = 0 := by
    ext ac bd
    have hmem : (realignAC M).mulVecLin (Pi.single bd 1) ∈ (⊥ : Submodule ℂ _) := by
      rw [← hrange]
      exact LinearMap.mem_range_self _ _
    have hzero : (realignAC M) *ᵥ Pi.single bd 1 = 0 := by
      simpa [mulVecLin_apply] using hmem
    have hval := congrFun hzero ac
    simpa [mulVec, dotProduct, Pi.single_apply, mul_ite] using hval
  have hPT : partialTransposeB M = 0 := by
    ext ⟨a, d⟩ ⟨c, b⟩
    have := congrFun (congrFun hrealign (a, c)) (b, d)
    simpa [partialTransposeB, realignAC] using this
  rw [hPT, Matrix.rank_zero]
  exact Nat.zero_le _

end LocalEquivalence

/-! ### Part 3: Pure Linear-Algebra Toolkit for the Unified Induction -/

section LinearAlgebraToolkit

/-- `schmidtRank M` equals the dimension of the span of all vectorized blocks `blockVec M a c`. -/
@[category API, AMS 15 81]
theorem schmidtRank_eq_finrank_span {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C]
    (M : Matrix (A × B) (C × D) ℂ) :
    schmidtRank M =
      Module.finrank ℂ (Submodule.span ℂ (Set.range (fun ac : A × C => blockVec M ac.1 ac.2))) := by
  unfold schmidtRank
  rw [← Matrix.rank_transpose]
  unfold Matrix.rank
  have hsub : LinearMap.range (realignAC M)ᵀ.mulVecLin =
      Submodule.span ℂ (Set.range (fun ac : A × C => blockVec M ac.1 ac.2)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : (realignAC M)ᵀ *ᵥ v = ∑ ac : A × C, v ac • blockVec M ac.1 ac.2 := by
        ext ⟨b, d⟩
        simp [mulVec, dotProduct, transpose_apply, realignAC, blockVec, Finset.sum_apply, mul_comm]
      rw [mulVecLin_apply, hv]
      exact Submodule.sum_mem _ fun ac _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨ac, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨ac, rfl⟩
      refine ⟨Pi.single ac 1, ?_⟩
      ext ⟨b, d⟩
      simp [mulVecLin_apply, mulVec, dotProduct, transpose_apply, realignAC, blockVec,
        Pi.single_apply, mul_ite]
  exact congrArg (fun S : Submodule ℂ (B × D → ℂ) => Module.finrank ℂ S) hsub

/-- Any single block-column's span dimension is at most `schmidtRank M`. -/
@[category API, AMS 15 81]
theorem colBlockDim_le_schmidtRank {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C]
    (M : Matrix (A × B) (C × D) ℂ) (c : C) :
    colBlockDim M c ≤ schmidtRank M := by
  rw [schmidtRank_eq_finrank_span]
  unfold colBlockDim
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨(a, c), rfl⟩

/-- If `schmidtRank M > 0`, some block-column has positive span dimension. -/
@[category API, AMS 15 81]
theorem exists_colBlockDim_pos {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C]
    (M : Matrix (A × B) (C × D) ℂ) (hpos : 0 < schmidtRank M) :
    ∃ c : C, 0 < colBlockDim M c := by
  by_contra h
  push_neg at h
  have hzero : ∀ a : A, ∀ c : C, blockVec M a c = 0 := by
    intro a c
    have hbot : Submodule.span ℂ (Set.range (fun a' : A => blockVec M a' c)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (h c))
    have hmem : blockVec M a c ∈ (⊥ : Submodule ℂ (B × D → ℂ)) := by
      rw [← hbot]
      exact Submodule.subset_span ⟨a, rfl⟩
    exact (Submodule.mem_bot ℂ).mp hmem
  have hspan : Submodule.span ℂ (Set.range (fun ac : A × C => blockVec M ac.1 ac.2)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨ac, rfl⟩
    exact hzero ac.1 ac.2
  rw [schmidtRank_eq_finrank_span, hspan, finrank_bot] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Matrix rank is at most the number of rows. -/
@[category API, AMS 15 81]
theorem rank_le_card_rows {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    X.rank ≤ Fintype.card m := by
  unfold Matrix.rank
  calc Module.finrank ℂ (LinearMap.range X.mulVecLin)
      ≤ Module.finrank ℂ (m → ℂ) := Submodule.finrank_le _
    _ = Fintype.card m := by simp

/-- Subadditivity of matrix rank across three row-submatrices covering all rows of `X`. -/
@[category API, AMS 15 81]
theorem rank_le_sum_three_row_covers {m m₁ m₂ m₃ n : Type*}
    [Fintype m] [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype n]
    [DecidableEq m] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]
    (X : Matrix m n ℂ) (f₁ : m₁ → m) (f₂ : m₂ → m) (f₃ : m₃ → m)
    (hcover : ∀ i : m, (∃ x, f₁ x = i) ∨ (∃ x, f₂ x = i) ∨ (∃ x, f₃ x = i)) :
    X.rank ≤ (X.submatrix f₁ id).rank + (X.submatrix f₂ id).rank + (X.submatrix f₃ id).rank := by
  rw [← Matrix.rank_transpose X, ← Matrix.rank_transpose (X.submatrix f₁ id),
      ← Matrix.rank_transpose (X.submatrix f₂ id), ← Matrix.rank_transpose (X.submatrix f₃ id)]
  let R := LinearMap.range Xᵀ.mulVecLin
  let R₁ := LinearMap.range (X.submatrix f₁ id)ᵀ.mulVecLin
  let R₂ := LinearMap.range (X.submatrix f₂ id)ᵀ.mulVecLin
  let R₃ := LinearMap.range (X.submatrix f₃ id)ᵀ.mulVecLin
  have hle : R ≤ (R₁ ⊔ R₂) ⊔ R₃ := by
    rintro _ ⟨v, rfl⟩
    have hv : Xᵀ *ᵥ v = ∑ i : m, v i • (Xᵀ *ᵥ Pi.single i 1) := by
      ext j
      simp [mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_ite, mul_comm]
    rw [mulVecLin_apply, hv]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rcases hcover i with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · apply Submodule.mem_sup_left; apply Submodule.mem_sup_left
      refine ⟨Pi.single x 1, ?_⟩
      ext j
      simp [mulVecLin_apply, mulVec, dotProduct, transpose_apply, submatrix_apply,
        Pi.single_apply, mul_ite]
    · apply Submodule.mem_sup_left; apply Submodule.mem_sup_right
      refine ⟨Pi.single x 1, ?_⟩
      ext j
      simp [mulVecLin_apply, mulVec, dotProduct, transpose_apply, submatrix_apply,
        Pi.single_apply, mul_ite]
    · apply Submodule.mem_sup_right
      refine ⟨Pi.single x 1, ?_⟩
      ext j
      simp [mulVecLin_apply, mulVec, dotProduct, transpose_apply, submatrix_apply,
        Pi.single_apply, mul_ite]
  have hmono := Submodule.finrank_mono hle
  have hsup1 := Submodule.finrank_sup_add_finrank_inf_eq (R₁ ⊔ R₂) R₃
  have hsup2 := Submodule.finrank_sup_add_finrank_inf_eq R₁ R₂
  have e0 : Xᵀ.rank = Module.finrank ℂ R := rfl
  have e1 : (X.submatrix f₁ id)ᵀ.rank = Module.finrank ℂ R₁ := rfl
  have e2 : (X.submatrix f₂ id)ᵀ.rank = Module.finrank ℂ R₂ := rfl
  have e3 : (X.submatrix f₃ id)ᵀ.rank = Module.finrank ℂ R₃ := rfl
  omega

/-- Block-triangular rank superadditivity: if column `c₀` vanishes on rows `Iᶜ`,
then `rank P₁ + rank N_bot ≤ rank N`. -/
@[category API, AMS 15 81]
theorem block_lower_zero_rank_add_le {A B C D' : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D']
    [DecidableEq A] [DecidableEq C]
    (N : Matrix (A × B) (C × D') ℂ) (I : Finset A) (c₀ : C)
    (hzero : ∀ a : A, a ∉ I → ∀ b : B, ∀ d : D', N (a, b) (c₀, d) = 0) :
    let P₁ : Matrix ({a : A // a ∈ I} × B) D' ℂ := fun ab d => N (ab.1.1, ab.2) (c₀, d)
    let N_bot : Matrix ({a : A // a ∉ I} × B) (C × D') ℂ := fun ab cd => N (ab.1.1, ab.2) cd
    P₁.rank + N_bot.rank ≤ N.rank := by
  intro P₁ N_bot
  let V : Submodule ℂ (A × B → ℂ) := LinearMap.range N.mulVecLin
  let π_bot : (A × B → ℂ) →ₗ[ℂ] ({a : A // a ∉ I} × B → ℂ) :=
    { toFun := fun v ab => v (ab.1.1, ab.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : V →ₗ[ℂ] ({a : A // a ∉ I} × B → ℂ) := π_bot.domRestrict V
  have hrn : Module.finrank ℂ (LinearMap.range φ) + Module.finrank ℂ (LinearMap.ker φ) =
      Module.finrank ℂ V :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hbot_le : LinearMap.range N_bot.mulVecLin ≤ LinearMap.range φ := by
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨N *ᵥ w, ⟨w, rfl⟩⟩, ?_⟩
    ext ⟨⟨a, ha⟩, b⟩
    rfl
  have hbot_rank : N_bot.rank ≤ Module.finrank ℂ (LinearMap.range φ) :=
    Submodule.finrank_mono hbot_le
  let πtop : (A × B → ℂ) →ₗ[ℂ] ({a : A // a ∈ I} × B → ℂ) :=
    { toFun := fun v ab => v (ab.1.1, ab.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ : V →ₗ[ℂ] ({a : A // a ∈ I} × B → ℂ) := πtop.domRestrict V
  have htop_le : LinearMap.range P₁.mulVecLin ≤ (LinearMap.ker φ).map ψ := by
    rintro _ ⟨w, rfl⟩
    let w_ext : C × D' → ℂ := fun cd => if cd.1 = c₀ then w cd.2 else 0
    have hmemV : N *ᵥ w_ext ∈ V := ⟨w_ext, rfl⟩
    have hmemK : (⟨N *ᵥ w_ext, hmemV⟩ : V) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      ext ⟨⟨a, ha⟩, b⟩
      simp only [φ, LinearMap.domRestrict_apply, π_bot, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.zero_apply, mulVec, dotProduct, Fintype.sum_prod_type, w_ext, mul_ite, mul_zero]
      rw [Fintype.sum_eq_single c₀]
      · exact Finset.sum_eq_zero fun d _ => by simp [hzero a ha b d]
      · intro x hx
        exact Finset.sum_eq_zero fun d _ => if_neg hx
    refine Submodule.mem_map.mpr ⟨⟨N *ᵥ w_ext, hmemV⟩, hmemK, ?_⟩
    ext ⟨⟨a, ha⟩, b⟩
    simp only [ψ, LinearMap.domRestrict_apply, πtop, LinearMap.coe_mk, AddHom.coe_mk,
      mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, w_ext, mul_ite, mul_zero]
    rw [Fintype.sum_eq_single c₀]
    · simp [P₁]
    · intro x hx
      exact Finset.sum_eq_zero fun d _ => if_neg hx
  have htop_rank : P₁.rank ≤ Module.finrank ℂ (LinearMap.ker φ) :=
    (Submodule.finrank_mono htop_le).trans (Submodule.finrank_map_le ψ _)
  have hV : N.rank = Module.finrank ℂ V := rfl
  omega

/-- Extract a maximal linearly independent subset of indices `I : Finset A` spanning `range f`. -/
@[category API, AMS 15 81]
theorem exists_basis_subset_of_span {A E : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup E] [Module ℂ E] (f : A → E) :
    ∃ I : Finset A,
      I.card = Module.finrank ℂ (Submodule.span ℂ (Set.range f)) ∧
      LinearIndependent ℂ (fun a : I => f a.1) ∧
      ∀ a : A, f a ∈ Submodule.span ℂ (Set.range (fun x : I => f x.1)) := by
  classical
  let P : ℕ → Prop := fun k => ∃ I : Finset A, I.card = k ∧ LinearIndependent ℂ (fun a : I => f a.1)
  have hP0 : P 0 := ⟨∅, rfl, linearIndependent_empty_type⟩
  let k := Nat.findGreatest P (Fintype.card A)
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le _) hP0
  rcases hPk with ⟨I, hIcard, hIlin⟩
  have hspan_all : ∀ a : A, f a ∈ Submodule.span ℂ (Set.range (fun x : I => f x.1)) := by
    intro a
    by_contra hnotmem
    have haI : a ∉ I := by
      intro ha
      exact hnotmem (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    let I' : Finset A := insert a I
    have hI'card : I'.card = k + 1 := by
      rw [Finset.card_insert_of_notMem haI, hIcard]
    have hI'lin : LinearIndependent ℂ (fun x : I' => f x.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : ∑ x : I', g x • f x.1 =
          g ⟨a, Finset.mem_insert_self a I⟩ • f a +
          ∑ x : I, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
        have h1 : ∑ x : I', g x • f x.1 =
            ∑ x ∈ I'.attach, g x • f x.1 := rfl
        rw [h1]
        have h2 : ∑ x ∈ I'.attach, g x • f x.1 =
            ∑ y ∈ I', (if hy : y ∈ I' then g ⟨y, hy⟩ • f y else 0) := by
          rw [← Finset.sum_attach I' (fun y => if hy : y ∈ I' then g ⟨y, hy⟩ • f y else 0)]
          refine Finset.sum_congr rfl fun x _ => by simp [x.2]
        rw [h2, Finset.sum_insert haI]
        rw [dif_pos (show a ∈ I' from Finset.mem_insert_self a I)]
        congr 1
        rw [← Finset.sum_attach I (fun y => if hy : y ∈ I' then g ⟨y, hy⟩ • f y else 0)]
        refine Finset.sum_congr rfl fun x _ => by
          have hx' : x.1 ∈ I' := Finset.mem_insert_of_mem x.2
          simp [hx']
      rw [hsplit] at hg
      have hga : g ⟨a, Finset.mem_insert_self a I⟩ = 0 := by
        by_contra hne
        have hmem : f a ∈ Submodule.span ℂ (Set.range (fun x : I => f x.1)) := by
          have heq : f a = (g ⟨a, Finset.mem_insert_self a I⟩)⁻¹ •
              (-(∑ x : I, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1)) := by
            have hneg : g ⟨a, Finset.mem_insert_self a I⟩ • f a =
                -(∑ x : I, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1) :=
              eq_neg_of_add_eq_zero_left hg
            rw [← hneg, inv_smul_smul₀ hne]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.neg_mem _
            (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)))
        exact hnotmem hmem
      rw [hga, zero_smul, zero_add] at hg
      have hrest := Fintype.linearIndependent_iff.mp hIlin
        (fun x : I => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hg
      intro ⟨y, hy⟩
      rcases Finset.mem_insert.mp hy with rfl | hyI
      · exact hga
      · exact hrest ⟨y, hyI⟩
    have hle : k + 1 ≤ k := Nat.le_findGreatest (by
      rw [← hI'card]
      exact Finset.card_le_univ I') ⟨I', hI'card, hI'lin⟩
    omega
  have hspan_eq : Submodule.span ℂ (Set.range (fun x : I => f x.1)) =
      Submodule.span ℂ (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hspan_all a
  refine ⟨I, ?_, hIlin, hspan_all⟩
  rw [← hspan_eq, finrank_span_eq_card hIlin, Fintype.card_coe]

/-- **Zariski-Generic Sweep Lemma (Song–Chen–Sun–Hu Lemma 8(i)):**
Over the infinite field `ℂ`, if `g₀ : J → E` is linearly independent, then for any perturbation
`g₁ : J → E` there exists a nonzero scalar `lam : ℂ` keeping `g₀ + lam • g₁` linearly independent. -/
@[category API, AMS 15 81]
theorem exists_scalar_linearIndependent {J B D : Type*}
    [Fintype J] [DecidableEq J] [Fintype B] [Fintype D]
    (g₀ g₁ : J → (B × D → ℂ))
    (hg₀ : LinearIndependent ℂ g₀) :
    ∃ lam : ℂ, lam ≠ 0 ∧ LinearIndependent ℂ (fun j => g₀ j + lam • g₁ j) := by
  let F : (J → ℂ) →ₗ[ℂ] (B × D → ℂ) :=
    { toFun := fun c => ∑ j : J, c j • g₀ j
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker F = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    ext j
    exact Fintype.linearIndependent_iff.mp hg₀ c hc j
  obtain ⟨L, hLF⟩ := LinearMap.exists_leftInverse_of_injective F hker
  have hLg₀ : ∀ i : J, L (g₀ i) = Pi.single i 1 := by
    intro i
    have hFi : F (Pi.single i 1) = g₀ i := by
      simp [F, Pi.single_apply, ite_smul]
    have hcomp := LinearMap.congr_fun hLF (Pi.single i 1)
    simpa [hFi] using hcomp
  let T : Matrix J J (Polynomial ℂ) :=
    fun i j => (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (L (g₁ i) j)
  let p : Polynomial ℂ := T.det
  have hp0 : Polynomial.eval 0 p = 1 := by
    have hmap : Polynomial.eval 0 p = (T.map (Polynomial.evalRingHom 0)).det := by
      simpa [p] using RingHom.map_det (Polynomial.evalRingHom 0) T
    have hT0 : T.map (Polynomial.evalRingHom 0) = 1 := by
      ext i j
      rw [show (T.map (Polynomial.evalRingHom 0)) i j = Polynomial.eval 0 (T i j) from rfl]
      by_cases hij : i = j <;> simp [T, hij, Matrix.one_apply]
    rw [hmap, hT0, Matrix.det_one]
  have hpne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hp0
    exact zero_ne_one hp0
  obtain ⟨lam, _, hlam_notmem⟩ :=
    Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℂ)) (insert 0 p.roots.toFinset)
  have hlam0 : lam ≠ 0 := fun h => hlam_notmem (Finset.mem_insert.mpr (Or.inl h))
  have hlam_eval : Polynomial.eval lam p ≠ 0 := by
    intro heval
    have hroot : lam ∈ p.roots := (Polynomial.mem_roots hpne).mpr heval
    exact hlam_notmem (Finset.mem_insert.mpr (Or.inr (Multiset.mem_toFinset.mpr hroot)))
  refine ⟨lam, hlam0, ?_⟩
  let T_lam : Matrix J J ℂ := T.map (Polynomial.evalRingHom lam)
  have hdet_ne : T_lam.det ≠ 0 := by
    have hmap : Polynomial.eval lam p = T_lam.det := by
      simpa [p, T_lam] using RingHom.map_det (Polynomial.evalRingHom lam) T
    rw [← hmap]
    exact hlam_eval
  have hTlam_entry : ∀ i j : J, T_lam i j = L (g₀ i + lam • g₁ i) j := by
    intro i j
    rw [show T_lam i j = Polynomial.eval lam (T i j) from rfl]
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, hLg₀ i, smul_eq_mul]
    by_cases hij : i = j <;>
      simp [T_lam, T, hij, Pi.single_apply, eq_comm] <;> ring
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hLc : ∑ i : J, c i • L (g₀ i + lam • g₁ i) = 0 := by
    have h1 : L (∑ i : J, c i • (g₀ i + lam • g₁ i)) = 0 := by rw [hc, map_zero]
    simpa [map_sum, map_smul] using h1
  have hTmul : T_lamᵀ *ᵥ c = 0 := by
    ext j
    have hj := congrFun hLc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply]
    simpa [hTlam_entry, mul_comm] using hj
  have hunit : IsUnit T_lamᵀ :=
    (Matrix.isUnit_iff_isUnit_det T_lamᵀ).mpr (by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hdet_ne)
  obtain ⟨u, hu⟩ := hunit
  have hc0 : c = 0 := by
    have h1 : (↑u⁻¹ : Matrix J J ℂ) *ᵥ (T_lamᵀ *ᵥ c) = 0 := by rw [hTmul, mulVec_zero]
    rw [mulVec_mulVec, ← hu] at h1
    simpa using h1
  intro i
  exact congrFun hc0 i

/-- Column-space compressor: given `P : m × D`, build a two-sided invertible `R : D × (D₁ ⊕ D₂)`
with `|D₁| = P.rank` whose `D₂`-columns all lie in `ker P`. -/
@[category API, AMS 15 81]
theorem exists_col_compressor {m D : Type} [Fintype m] [Fintype D] [DecidableEq D]
    (P : Matrix m D ℂ) :
    ∃ (R : Matrix D (Fin P.rank ⊕ Fin (Fintype.card D - P.rank)) ℂ)
      (R' : Matrix (Fin P.rank ⊕ Fin (Fintype.card D - P.rank)) D ℂ),
      R * R' = 1 ∧ R' * R = 1 ∧
      ∀ (i : m) (d₂ : Fin (Fintype.card D - P.rank)), (P * R) i (Sum.inr d₂) = 0 := by
  let K₀ : Submodule ℂ (D → ℂ) := LinearMap.ker P.mulVecLin
  obtain ⟨W₀, hcompl⟩ := Submodule.exists_isCompl K₀
  have hrn : P.rank + Module.finrank ℂ K₀ = Fintype.card D := by
    have h := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    simpa [Matrix.rank, K₀, Module.finrank_pi_fintype] using h
  have hsup : Module.finrank ℂ K₀ + Module.finrank ℂ W₀ = Fintype.card D := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq K₀ W₀
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    simpa using h.symm
  have hKdim : Module.finrank ℂ K₀ = Fintype.card D - P.rank := by omega
  have hWdim : Module.finrank ℂ W₀ = P.rank := by omega
  let D₁ := Fin P.rank
  let D₂ := Fin (Fintype.card D - P.rank)
  let bW : Module.Basis D₁ ℂ W₀ := Module.finBasisOfFinrankEq ℂ W₀ hWdim
  let bK : Module.Basis D₂ ℂ K₀ := Module.finBasisOfFinrankEq ℂ K₀ hKdim
  let fwd : (D₁ ⊕ D₂ → ℂ) →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun v =>
        (∑ d₁ : D₁, v (Sum.inl d₁) • (bW d₁ : D → ℂ)) +
        (∑ d₂ : D₂, v (Sum.inr d₂) • (bK d₂ : D → ℂ))
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let wPart : W₀ := ∑ d₁ : D₁, v (Sum.inl d₁) • bW d₁
    let kPart : K₀ := ∑ d₂ : D₂, v (Sum.inr d₂) • bK d₂
    have hsum : (wPart : D → ℂ) + (kPart : D → ℂ) = 0 := by
      simpa [fwd, wPart, kPart, Submodule.coe_sum, Submodule.coe_smul] using hv
    have hk_eq : (kPart : D → ℂ) = -(wPart : D → ℂ) := eq_neg_of_add_eq_zero_right hsum
    have hk_mem_W : (kPart : D → ℂ) ∈ W₀ := by
      rw [hk_eq]
      exact W₀.neg_mem wPart.2
    have hk_bot : (kPart : D → ℂ) ∈ (⊥ : Submodule ℂ (D → ℂ)) := by
      rw [← hcompl.inf_eq_bot]
      exact ⟨kPart.2, hk_mem_W⟩
    have hk0 : kPart = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hk_bot)
    have hw0 : wPart = 0 := by
      apply Subtype.ext
      have : (wPart : D → ℂ) + 0 = 0 := by simpa [hk0] using hsum
      simpa using this
    have hvW := Fintype.linearIndependent_iff.mp bW.linearIndependent
      (fun d₁ => v (Sum.inl d₁)) hw0
    have hvK := Fintype.linearIndependent_iff.mp bK.linearIndependent
      (fun d₂ => v (Sum.inr d₂)) hk0
    ext x
    cases x with
    | inl d₁ => exact hvW d₁
    | inr d₂ => exact hvK d₂
  have hfin_eq : Module.finrank ℂ (D₁ ⊕ D₂ → ℂ) = Module.finrank ℂ (D → ℂ) := by
    simp [D₁, D₂] <;> omega
  have hbij : Function.Bijective fwd :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  let e : (D₁ ⊕ D₂ → ℂ) ≃ₗ[ℂ] (D → ℂ) := LinearEquiv.ofBijective fwd hbij
  let R : Matrix D (D₁ ⊕ D₂) ℂ := LinearMap.toMatrix' e.toLinearMap
  let R' : Matrix (D₁ ⊕ D₂) D ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hRR' : R * R' = 1 := by
    change LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have hc : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hc, LinearMap.toMatrix'_id]
  have hR'R : R' * R = 1 := by
    change LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have hc : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hc, LinearMap.toMatrix'_id]
  refine ⟨R, R', hRR', hR'R, ?_⟩
  intro i d₂
  have hcol : R *ᵥ Pi.single (Sum.inr d₂) (1 : ℂ) = (bK d₂ : D → ℂ) := by
    have h1 : R *ᵥ Pi.single (Sum.inr d₂) (1 : ℂ) = e (Pi.single (Sum.inr d₂) 1) := by
      exact LinearMap.toMatrix'_mulVec e.toLinearMap (Pi.single (Sum.inr d₂) 1)
    rw [h1]
    change fwd (Pi.single (Sum.inr d₂) 1) = (bK d₂ : D → ℂ)
    simp [fwd, Pi.single_apply]
  have hker_mem : P *ᵥ (bK d₂ : D → ℂ) = 0 := (bK d₂).2
  have hPR : (P * R) *ᵥ Pi.single (Sum.inr d₂) (1 : ℂ) = 0 := by
    rw [← mulVec_mulVec, hcol, hker_mem]
  have hi := congrFun hPR i
  simpa [mulVec, dotProduct, Pi.single_apply, mul_ite] using hi

end LinearAlgebraToolkit

/-! ### Part 4: Complete Unconditional Proof of the Partial-Transpose Inequality -/

section MainPartialTransposeProof

/-- **Core Theorem (Type 0):**
For every bipartite complex matrix `M`, `rank (M^{Γ_B}) ≤ Sr(M) * rank M`.
Proved unconditionally by strong induction on `schmidtRank M + Fintype.card A`. -/
@[category API, AMS 15 81]
theorem partialTranspose_rank_le_type0 :
    ∀ (n : ℕ) {A B C D : Type}
      [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      (M : Matrix (A × B) (C × D) ℂ),
      schmidtRank M + Fintype.card A = n →
      (partialTransposeB M).rank ≤ schmidtRank M * M.rank := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B C D _ _ _ _ _ _ _ _ M hn
    -- Base case: `Sr(M) = 0`
    by_cases hK0 : schmidtRank M = 0
    · exact partialTranspose_bound_of_sr_zero M hK0
    have hKpos : 0 < schmidtRank M := Nat.pos_of_ne_zero hK0
    -- Step 1: Maximize `colBlockDim N c` over all `N ~ M` and `c : C`
    let Q : ℕ → Prop := fun k => ∃ N : Matrix (A × B) (C × D) ℂ, ∃ c : C,
      LocallyEquiv M N ∧ colBlockDim N c = k
    obtain ⟨c_init, hc_init_pos⟩ := exists_colBlockDim_pos M hKpos
    have hQ_init : Q (colBlockDim M c_init) := ⟨M, c_init, locallyEquiv_refl M, rfl⟩
    let k₁ := Nat.findGreatest Q (schmidtRank M)
    have hk₁_le_K : k₁ ≤ schmidtRank M := Nat.findGreatest_le (schmidtRank M)
    have hk₁_ge_init : colBlockDim M c_init ≤ k₁ :=
      Nat.le_findGreatest (colBlockDim_le_schmidtRank M c_init) hQ_init
    have hk₁_pos : 0 < k₁ := lt_of_lt_of_le hc_init_pos hk₁_ge_init
    have hQk₁ : Q k₁ :=
      Nat.findGreatest_spec (colBlockDim_le_schmidtRank M c_init) hQ_init
    rcases hQk₁ with ⟨N₀, c₀, hMN₀, hcol_dim⟩
    have hk₁_max : ∀ N : Matrix (A × B) (C × D) ℂ, ∀ c : C,
        LocallyEquiv M N → colBlockDim N c ≤ k₁ := by
      intro N c hMN
      have hsrN : schmidtRank N = schmidtRank M := (locallyEquiv_invariants hMN).2.1
      have hleK : colBlockDim N c ≤ schmidtRank M := by
        rw [← hsrN]; exact colBlockDim_le_schmidtRank N c
      exact Nat.le_findGreatest hleK ⟨N, c, hMN, rfl⟩
    -- Step 2: Pick a basis subset `I : Finset A` of size `k₁` in column `c₀` of `N₀`,
    -- and eliminate column `c₀` on all rows `a ∉ I` via an invertible block-row matrix `U`.
    obtain ⟨I, hIcard_raw, hIlin, hIspan⟩ :=
      exists_basis_subset_of_span (fun a : A => blockVec N₀ a c₀)
    have hIcard : I.card = k₁ := hIcard_raw.trans hcol_dim
    have hcoeff_exists : ∀ a : A, ∃ α : I → ℂ,
        blockVec N₀ a c₀ = ∑ x : I, α x • blockVec N₀ x.1 c₀ := by
      intro a
      have hmem := hIspan a
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨α, hα⟩ := hmem
      exact ⟨α, hα.symm⟩
    choose α hα using hcoeff_exists
    let U : Matrix A A ℂ := fun a a' =>
      if a ∈ I then (if a = a' then 1 else 0)
      else (if a = a' then 1 else 0) - (if h : a' ∈ I then α a ⟨a', h⟩ else 0)
    let Uinv : Matrix A A ℂ := fun a a' =>
      if a ∈ I then (if a = a' then 1 else 0)
      else (if a = a' then 1 else 0) + (if h : a' ∈ I then α a ⟨a', h⟩ else 0)
    -- `U = 1 - E` and `Uinv = 1 + E`, where `E` is supported on rows `a ∉ I` and columns in `I`,
    -- so `E * E = 0` and `U`, `Uinv` are mutually inverse.
    let E : Matrix A A ℂ := fun a a' =>
      if a ∈ I then 0 else (if h : a' ∈ I then α a ⟨a', h⟩ else 0)
    have hU_eq : U = 1 - E := by
      ext a a'
      rw [Matrix.sub_apply, Matrix.one_apply]
      simp only [U, E]
      split_ifs <;> simp
    have hUinv_eq : Uinv = 1 + E := by
      ext a a'
      rw [Matrix.add_apply, Matrix.one_apply]
      simp only [Uinv, E]
      split_ifs <;> simp
    have hEE : E * E = 0 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ I
      · simp [E, hx]
      · simp [E, hx]
    have hUUinv : U * Uinv = 1 := by
      rw [hU_eq, hUinv_eq]
      calc (1 - E) * (1 + E) = 1 - E * E := by noncomm_ring
        _ = 1 := by rw [hEE, sub_zero]
    have hUinvU : Uinv * U = 1 := by
      rw [hU_eq, hUinv_eq]
      calc (1 + E) * (1 - E) = 1 - E * E := by noncomm_ring
        _ = 1 := by rw [hEE, sub_zero]
    have hUunit : IsUnit U := isUnit_iff_exists.mpr ⟨Uinv, hUUinv, hUinvU⟩
    let N₁ : Matrix (A × B) (C × D) ℂ :=
      (U ⊗ₖ (1 : Matrix B B ℂ)) * N₀ * ((1 : Matrix C C ℂ) ⊗ₖ (1 : Matrix D D ℂ))
    have hN₀N₁ : LocallyEquiv N₀ N₁ :=
      ⟨U, 1, 1, 1, hUunit, isUnit_one, isUnit_one, isUnit_one, rfl⟩
    have hMN₁ : LocallyEquiv M N₁ := locallyEquiv_trans hMN₀ hN₀N₁
    have hN₁_entry : ∀ a b c d, N₁ (a, b) (c, d) = ∑ a' : A, U a a' * N₀ (a', b) (c, d) := by
      intro a b c d
      simp only [N₁, Matrix.one_kronecker_one, Matrix.mul_one, mul_apply, kroneckerMap_apply,
        Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hN₁_I : ∀ a : I, blockVec N₁ a.1 c₀ = blockVec N₀ a.1 c₀ := by
      intro ⟨a, haI⟩
      ext ⟨b, d⟩
      simp only [blockVec, hN₁_entry, U, haI, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
    have hN₁_lin : LinearIndependent ℂ (fun a : I => blockVec N₁ a.1 c₀) := by
      simpa [hN₁_I] using hIlin
    have hN₁_zero : ∀ a : A, a ∉ I → blockVec N₁ a c₀ = 0 := by
      intro a haI
      ext ⟨b, d⟩
      simp only [blockVec, hN₁_entry, Pi.zero_apply, U, haI, ↓reduceIte, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      have hsum : ∑ x : A, (if h : x ∈ I then α a ⟨x, h⟩ else 0) * N₀ (x, b) (c₀, d) =
          ∑ x : I, α a x * N₀ (x.1, b) (c₀, d) := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        · rw [← Finset.sum_attach I]
          exact Finset.sum_congr (Finset.univ_eq_attach I).symm fun x _ => by simp [x.2]
        · intro x _ hx
          simp [hx]
      rw [hsum]
      have hα_bd := congrFun (hα a) (b, d)
      simp only [blockVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hα_bd
      linear_combination hα_bd
    -- Step 3: Maximality of `k₁` forces every bottom block `N₁_{a, c}` (`a ∉ I`) into `V₁`
    let V₁ : Submodule ℂ (B × D → ℂ) :=
      Submodule.span ℂ (Set.range (fun x : I => blockVec N₁ x.1 c₀))
    have hbot_in_V₁ : ∀ a : A, a ∉ I → ∀ c : C, blockVec N₁ a c ∈ V₁ := by
      intro a₀ ha₀ c₁
      by_contra hnotV₁
      have hc₁_ne : c₁ ≠ c₀ := by
        intro heq
        subst heq
        rw [hN₁_zero a₀ ha₀] at hnotV₁
        exact hnotV₁ (Submodule.zero_mem V₁)
      let J := { a : A // a ∈ I } ⊕ Unit
      let g₀ : J → (B × D → ℂ) := fun j =>
        match j with
        | Sum.inl x => blockVec N₁ x.1 c₀
        | Sum.inr () => blockVec N₁ a₀ c₁
      let g₁ : J → (B × D → ℂ) := fun j =>
        match j with
        | Sum.inl x => blockVec N₁ x.1 c₁
        | Sum.inr () => 0
      have hg₀_lin : LinearIndependent ℂ g₀ := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        rw [Fintype.sum_sum_type] at hf
        simp only [Fintype.sum_unique, g₀] at hf
        have hfu : f (Sum.inr ()) = 0 := by
          by_contra hne
          have hmem : blockVec N₁ a₀ c₁ ∈ V₁ := by
            have heq : blockVec N₁ a₀ c₁ =
                (f (Sum.inr ()))⁻¹ • (-(∑ x : I, f (Sum.inl x) • blockVec N₁ x.1 c₀)) := by
              have hneg : f (Sum.inr ()) • blockVec N₁ a₀ c₁ =
                  -(∑ x : I, f (Sum.inl x) • blockVec N₁ x.1 c₀) :=
                eq_neg_of_add_eq_zero_right hf
              rw [← hneg, inv_smul_smul₀ hne]
            rw [heq]
            exact Submodule.smul_mem _ _ (Submodule.neg_mem _
              (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
                (Submodule.subset_span ⟨x, rfl⟩)))
          exact hnotV₁ hmem
        rw [hfu, zero_smul, add_zero] at hf
        have hfl := Fintype.linearIndependent_iff.mp hN₁_lin (fun x => f (Sum.inl x)) hf
        intro j
        cases j with
        | inl x => exact hfl x
        | inr u => cases u; exact hfu
      obtain ⟨lam, hlam0, hglam_lin⟩ := exists_scalar_linearIndependent g₀ g₁ hg₀_lin
      let W : Matrix C C ℂ := fun c c' =>
        (if c = c' then 1 else 0) + (if c = c₁ ∧ c' = c₀ then lam else 0)
      let Winv : Matrix C C ℂ := fun c c' =>
        (if c = c' then 1 else 0) - (if c = c₁ ∧ c' = c₀ then lam else 0)
      -- `W = 1 + E₁`, `Winv = 1 - E₁` with `E₁` supported at `(c₁, c₀)`, `c₁ ≠ c₀`, so `E₁ * E₁ = 0`.
      let E₁ : Matrix C C ℂ := fun c c' => if c = c₁ ∧ c' = c₀ then lam else 0
      have hE₁ : E₁ * E₁ = 0 := by
        ext c c'
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = c₀
        · have hx1 : ¬ x = c₁ := fun h => hc₁_ne (h.symm.trans hx)
          simp [E₁, hx1]
        · simp [E₁, hx]
      have hW_eq : W = 1 + E₁ := by
        ext c c'
        rw [Matrix.add_apply, Matrix.one_apply]
        all_goals simp only [W, E₁]
      have hWinv_eq : Winv = 1 - E₁ := by
        ext c c'
        rw [Matrix.sub_apply, Matrix.one_apply]
        all_goals simp only [Winv, E₁]
      have hWW : W * Winv = 1 := by
        rw [hW_eq, hWinv_eq]
        calc (1 + E₁) * (1 - E₁) = 1 - E₁ * E₁ := by noncomm_ring
          _ = 1 := by rw [hE₁, sub_zero]
      have hWW' : Winv * W = 1 := by
        rw [hW_eq, hWinv_eq]
        calc (1 - E₁) * (1 + E₁) = 1 - E₁ * E₁ := by noncomm_ring
          _ = 1 := by rw [hE₁, sub_zero]
      have hWunit : IsUnit W := isUnit_iff_exists.mpr ⟨Winv, hWW, hWW'⟩
      let Nlam : Matrix (A × B) (C × D) ℂ :=
        ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) * N₁ * (W ⊗ₖ (1 : Matrix D D ℂ))
      have hMNlam : LocallyEquiv M Nlam :=
        locallyEquiv_trans hMN₁ ⟨1, 1, W, 1, isUnit_one, isUnit_one, hWunit, isUnit_one, rfl⟩
      have hNlam_entry : ∀ a b c d, Nlam (a, b) (c, d) = ∑ c' : C, N₁ (a, b) (c', d) * W c' c := by
        intro a b c d
        simp only [Nlam, Matrix.one_kronecker_one, Matrix.one_mul, mul_apply, kroneckerMap_apply,
          Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hWc₀ : ∀ c' : C, W c' c₀ = (if c' = c₀ then 1 else 0) + (if c' = c₁ then lam else 0) := by
        intro c'
        simp only [W, and_true]
      have hNlam_c₀ : ∀ a : A, blockVec Nlam a c₀ = blockVec N₁ a c₀ + lam • blockVec N₁ a c₁ := by
        intro a
        ext ⟨b, d⟩
        simp only [blockVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hNlam_entry, hWc₀, mul_add,
          Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        ring
      let hvec : J → (B × D → ℂ) := fun j =>
        match j with
        | Sum.inl x => blockVec Nlam x.1 c₀
        | Sum.inr () => blockVec Nlam a₀ c₀
      have hhvec_lin : LinearIndependent ℂ hvec := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        have hscaled : ∑ j : J,
            (match j with | Sum.inl x => f (Sum.inl x) | Sum.inr () => f (Sum.inr ()) * lam) •
            (g₀ j + lam • g₁ j) = 0 := by
          rw [Fintype.sum_sum_type] at hf ⊢
          simp only [Fintype.sum_unique, hvec, g₀, g₁, smul_zero, add_zero] at hf ⊢
          have htop : ∑ x : I, f (Sum.inl x) • blockVec Nlam x.1 c₀ =
              ∑ x : I, f (Sum.inl x) • (blockVec N₁ x.1 c₀ + lam • blockVec N₁ x.1 c₁) :=
            Finset.sum_congr rfl fun x _ => by rw [hNlam_c₀ x.1]
          have hbot : f (Sum.inr ()) • blockVec Nlam a₀ c₀ =
              (f (Sum.inr ()) * lam) • blockVec N₁ a₀ c₁ := by
            rw [hNlam_c₀ a₀, hN₁_zero a₀ ha₀, zero_add, mul_smul]
          rw [← htop, ← hbot]
          exact hf
        have hzero := Fintype.linearIndependent_iff.mp hglam_lin _ hscaled
        intro j
        cases j with
        | inl x => exact hzero (Sum.inl x)
        | inr u =>
          cases u
          have hmul : f (Sum.inr ()) * lam = 0 := hzero (Sum.inr ())
          exact (mul_eq_zero.mp hmul).resolve_right hlam0
      have hsub_le : Submodule.span ℂ (Set.range hvec) ≤
          Submodule.span ℂ (Set.range (fun a : A => blockVec Nlam a c₀)) := by
        apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩
        cases j with
        | inl x => exact ⟨x.1, rfl⟩
        | inr _ => exact ⟨a₀, rfl⟩
      have hdim_ge : k₁ + 1 ≤ colBlockDim Nlam c₀ := by
        unfold colBlockDim
        calc k₁ + 1
            = I.card + 1 := by rw [hIcard]
          _ = Fintype.card J := by
              simp [J, Fintype.card_sum, Fintype.card_coe]
          _ = Module.finrank ℂ (Submodule.span ℂ (Set.range hvec)) :=
              (finrank_span_eq_card hhvec_lin).symm
          _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun a : A => blockVec Nlam a c₀))) :=
              Submodule.finrank_mono hsub_le
      have hdim_le : colBlockDim Nlam c₀ ≤ k₁ := hk₁_max Nlam c₀ hMNlam
      omega

    -- Step 4: Compress the column space of `P₁` (the `I`-rows of column `c₀` in `N₁`)
    let P₁ : Matrix ({a : A // a ∈ I} × B) D ℂ := fun ab d => N₁ (ab.1.1, ab.2) (c₀, d)
    obtain ⟨R, R', hRR', hR'R, hPR_zero⟩ := exists_col_compressor P₁
    let D₁ := Fin P₁.rank
    let D₂ := Fin (Fintype.card D - P₁.rank)
    let N₂ : Matrix (A × B) (C × (D₁ ⊕ D₂)) ℂ := N₁ * ((1 : Matrix C C ℂ) ⊗ₖ R)
    have hInv₂ := right_colChange_invariants N₁ R R' hRR' hR'R
    have hInv₁ := locallyEquiv_invariants hMN₁
    have hN₂_rank : N₂.rank = M.rank := hInv₂.1.trans hInv₁.1
    have hN₂_sr : schmidtRank N₂ = schmidtRank M := hInv₂.2.1.trans hInv₁.2.1
    have hN₂_PT : (partialTransposeB N₂).rank = (partialTransposeB M).rank :=
      hInv₂.2.2.trans hInv₁.2.2

    have hN₂_entry : ∀ a b c d', N₂ (a, b) (c, d') = ∑ d : D, N₁ (a, b) (c, d) * R d d' := by
      intro a b c d'
      simp only [N₂, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Fintype.sum_eq_single c]
      · simp
      · intro x hx
        simp [hx]

    have hN₂_zero_bot_c₀ : ∀ a : A, a ∉ I → ∀ b : B, ∀ d' : D₁ ⊕ D₂,
        N₂ (a, b) (c₀, d') = 0 := by
      intro a ha b d'
      rw [hN₂_entry]
      refine Finset.sum_eq_zero fun d _ => ?_
      have h0 := congrFun (hN₁_zero a ha) (b, d)
      simp only [blockVec, Pi.zero_apply] at h0
      rw [h0, zero_mul]

    have hN₂_zero_top_D₂ : ∀ x : I, ∀ b : B, ∀ d₂ : D₂,
        N₂ (x.1, b) (c₀, Sum.inr d₂) = 0 := by
      intro x b d₂
      rw [hN₂_entry]
      have h0 := hPR_zero (x, b) d₂
      rw [Matrix.mul_apply] at h0
      simpa [P₁] using h0

    let mapR : (B × D → ℂ) →ₗ[ℂ] (B × (D₁ ⊕ D₂) → ℂ) :=
      { toFun := fun v bd' => ∑ d : D, v (bd'.1, d) * R d bd'.2
        map_add' := fun v₁ v₂ => by ext ⟨b, d'⟩; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by ext ⟨b, d'⟩; simp [mul_assoc, Finset.mul_sum] }
    have hmapR_block : ∀ a c, mapR (blockVec N₁ a c) = blockVec N₂ a c := by
      intro a c; ext ⟨b, d'⟩; exact (hN₂_entry a b c d').symm

    let V₂ : Submodule ℂ (B × (D₁ ⊕ D₂) → ℂ) :=
      Submodule.span ℂ (Set.range (fun x : I => blockVec N₂ x.1 c₀))
    have hbot_in_V₂ : ∀ a : A, a ∉ I → ∀ c : C, blockVec N₂ a c ∈ V₂ := by
      intro a ha c
      have hmem := hbot_in_V₁ a ha c
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨β, hβ⟩ := hmem
      have happly : mapR (∑ x : I, β x • blockVec N₁ x.1 c₀) = mapR (blockVec N₁ a c) :=
        congrArg mapR hβ
      rw [map_sum, hmapR_block] at happly
      rw [← happly]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [map_smul, hmapR_block]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

    -- Step 5: Three-way row cover of `partialTransposeB N₂`
    let f₁ : ({a : A // a ∈ I} × D₁) → (A × (D₁ ⊕ D₂)) := fun x => (x.1.1, Sum.inl x.2)
    let f₂ : ({a : A // a ∈ I} × D₂) → (A × (D₁ ⊕ D₂)) := fun x => (x.1.1, Sum.inr x.2)
    let f₃ : ({a : A // a ∉ I} × (D₁ ⊕ D₂)) → (A × (D₁ ⊕ D₂)) := fun x => (x.1.1, x.2)
    have hcover : ∀ i : A × (D₁ ⊕ D₂),
        (∃ x, f₁ x = i) ∨ (∃ x, f₂ x = i) ∨ (∃ x, f₃ x = i) := by
      rintro ⟨a, d'⟩
      by_cases ha : a ∈ I
      · cases d' with
        | inl d₁ => exact Or.inl ⟨(⟨a, ha⟩, d₁), rfl⟩
        | inr d₂ => exact Or.inr (Or.inl ⟨(⟨a, ha⟩, d₂), rfl⟩)
      · exact Or.inr (Or.inr ⟨(⟨a, ha⟩, d'), rfl⟩)
    have hsplit := rank_le_sum_three_row_covers (partialTransposeB N₂) f₁ f₂ f₃ hcover

    -- Bound 1: `rank (submatrix f₁ id) ≤ k₁ * P₁.rank`
    have hB1 : ((partialTransposeB N₂).submatrix f₁ id).rank ≤ k₁ * P₁.rank := by
      calc ((partialTransposeB N₂).submatrix f₁ id).rank
          ≤ Fintype.card ({a : A // a ∈ I} × D₁) := rank_le_card_rows _
        _ = I.card * P₁.rank := by simp [D₁, Fintype.card_prod, Fintype.card_coe]
        _ = k₁ * P₁.rank := by rw [hIcard]

    -- Bound 2: Induction on `N_top_R : ({a ∈ I} × B) × (C × D₂)`
    let N_top_R : Matrix ({a : A // a ∈ I} × B) (C × D₂) ℂ :=
      fun ab cd => N₂ (ab.1.1, ab.2) (cd.1, Sum.inr cd.2)
    have hsub₂_eq : (partialTransposeB N₂).submatrix f₂ id = partialTransposeB N_top_R := by
      ext ⟨x, d₂⟩ ⟨c, b⟩; rfl
    have hN_top_R_rank : N_top_R.rank ≤ N₂.rank := by
      have hsub : N_top_R = N₂.submatrix (fun ab => (ab.1.1, ab.2)) (fun cd => (cd.1, Sum.inr cd.2)) := rfl
      rw [hsub]
      exact rank_submatrix_le N₂ _ _
    have hN_top_R_sr : schmidtRank N_top_R ≤ schmidtRank N₂ - k₁ := by
      let W_all : Submodule ℂ (B × (D₁ ⊕ D₂) → ℂ) :=
        Submodule.span ℂ (Set.range (fun ac : A × C => blockVec N₂ ac.1 ac.2))
      let π₂ : (B × (D₁ ⊕ D₂) → ℂ) →ₗ[ℂ] (B × D₂ → ℂ) :=
        { toFun := fun v bd₂ => v (bd₂.1, Sum.inr bd₂.2)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let ψ : W_all →ₗ[ℂ] (B × D₂ → ℂ) := π₂.domRestrict W_all
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      have hW_dim : Module.finrank ℂ W_all = schmidtRank N₂ :=
        (schmidtRank_eq_finrank_span N₂).symm
      have hV₂_le_W : V₂ ≤ W_all := by
        apply Submodule.span_mono
        rintro _ ⟨x, rfl⟩
        exact ⟨(x.1, c₀), rfl⟩
      have hV₂_in_ker : ∀ v ∈ V₂, π₂ v = 0 := by
        intro v hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        obtain ⟨β, rfl⟩ := hv
        ext ⟨b, d₂⟩
        simp only [π₂, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, blockVec, Pi.zero_apply]
        exact Finset.sum_eq_zero fun x _ => by rw [hN₂_zero_top_D₂ x b d₂, mul_zero]
      have hV₂_lin : LinearIndependent ℂ (fun x : I => blockVec N₂ x.1 c₀) := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        have hback : ∑ x : I, f x • blockVec N₁ x.1 c₀ = 0 := by
          ext ⟨b, d⟩
          have h1 : ∑ d' : D₁ ⊕ D₂, (∑ x : I, f x • blockVec N₂ x.1 c₀) (b, d') * R' d' d = 0 := by
            rw [hf]; simp
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockVec, hN₂_entry] at h1
          have h2 : ∑ x : I, f x * N₁ (x.1, b) (c₀, d) = 0 := by
            calc ∑ x : I, f x * N₁ (x.1, b) (c₀, d)
                = ∑ x : I, f x * ∑ d₀ : D, N₁ (x.1, b) (c₀, d₀) * (R * R') d₀ d := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [hRR']; simp [Matrix.one_apply]
              _ = ∑ d' : D₁ ⊕ D₂, (∑ x : I, f x * ∑ d₀ : D, N₁ (x.1, b) (c₀, d₀) * R d₀ d') * R' d' d := by
                  simp only [mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
                  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
                  exact Finset.sum_comm
              _ = 0 := h1
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockVec] using h2
        exact Fintype.linearIndependent_iff.mp hN₁_lin f hback
      have hV₂_dim : Module.finrank ℂ V₂ = k₁ := by
        rw [finrank_span_eq_card hV₂_lin, Fintype.card_coe, hIcard]
      let ιV : V₂ →ₗ[ℂ] LinearMap.ker ψ :=
        { toFun := fun v => ⟨⟨v.1, hV₂_le_W v.2⟩, hV₂_in_ker v.1 v.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hιV_inj : Function.Injective ιV := fun v₁ v₂ h =>
        Subtype.ext (congrArg (fun z => z.1.1) h)
      have hker_ge : k₁ ≤ Module.finrank ℂ (LinearMap.ker ψ) := by
        rw [← hV₂_dim]
        exact LinearMap.finrank_le_finrank_of_injective hιV_inj
      have hrange_ge : Submodule.span ℂ
          (Set.range (fun ac : {a : A // a ∈ I} × C => blockVec N_top_R ac.1 ac.2)) ≤
          LinearMap.range ψ := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨x, c⟩, rfl⟩
        refine ⟨⟨blockVec N₂ x.1 c, Submodule.subset_span ⟨(x.1, c), rfl⟩⟩, ?_⟩
        ext ⟨b, d₂⟩; rfl
      have hsr_le : schmidtRank N_top_R ≤ Module.finrank ℂ (LinearMap.range ψ) := by
        rw [schmidtRank_eq_finrank_span]
        exact Submodule.finrank_mono hrange_ge
      omega
    have hB2 : ((partialTransposeB N₂).submatrix f₂ id).rank ≤ (schmidtRank M - k₁) * N₂.rank := by
      rw [hsub₂_eq]
      have hcard_le : Fintype.card {a : A // a ∈ I} ≤ Fintype.card A := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ I
      have hlt : schmidtRank N_top_R + Fintype.card {a : A // a ∈ I} < n := by omega
      have hIH := ih _ hlt N_top_R rfl
      calc (partialTransposeB N_top_R).rank
          ≤ schmidtRank N_top_R * N_top_R.rank := hIH
        _ ≤ (schmidtRank M - k₁) * N₂.rank :=
            Nat.mul_le_mul (by omega) hN_top_R_rank

    -- Bound 3: Induction on `N_bot : ({a ∉ I} × B) × (C × (D₁ ⊕ D₂))`
    let N_bot : Matrix ({a : A // a ∉ I} × B) (C × (D₁ ⊕ D₂)) ℂ :=
      fun ab cd => N₂ (ab.1.1, ab.2) cd
    have hsub₃_eq : (partialTransposeB N₂).submatrix f₃ id = partialTransposeB N_bot := by
      ext ⟨x, d'⟩ ⟨c, b⟩; rfl
    have hN_bot_sr : schmidtRank N_bot ≤ k₁ := by
      rw [schmidtRank_eq_finrank_span]
      have hle : Submodule.span ℂ
          (Set.range (fun ac : {a : A // a ∉ I} × C => blockVec N_bot ac.1 ac.2)) ≤ V₂ := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨x, c⟩, rfl⟩
        exact hbot_in_V₂ x.1 x.2 c
      calc Module.finrank ℂ _
          ≤ Module.finrank ℂ V₂ := Submodule.finrank_mono hle
        _ ≤ Fintype.card I := finrank_range_le_card _
        _ = k₁ := by rw [Fintype.card_coe, hIcard]
    have hcard_bot_lt : Fintype.card {a : A // a ∉ I} < Fintype.card A := by
      have hsum : Fintype.card {a : A // a ∈ I} + Fintype.card {a : A // a ∉ I} = Fintype.card A := by
        simpa [Fintype.card_subtype] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun a : A => a ∈ I)
      rw [Fintype.card_coe, hIcard] at hsum
      omega
    have hB3 : ((partialTransposeB N₂).submatrix f₃ id).rank ≤ k₁ * N_bot.rank := by
      rw [hsub₃_eq]
      have hlt : schmidtRank N_bot + Fintype.card {a : A // a ∉ I} < n := by omega
      have hIH := ih _ hlt N_bot rfl
      exact hIH.trans (Nat.mul_le_mul_right _ hN_bot_sr)

    -- Combine Bounds 1, 2, 3 with block-triangular rank superadditivity
    let P₂ : Matrix ({a : A // a ∈ I} × B) (D₁ ⊕ D₂) ℂ :=
      fun ab d' => N₂ (ab.1.1, ab.2) (c₀, d')
    have hP₂_eq : P₂ = P₁ * R := by
      ext ⟨x, b⟩ d'; exact hN₂_entry x.1 b c₀ d'
    have hP₂_rank : P₂.rank = P₁.rank := by
      rw [hP₂_eq]; exact rank_mul_right_inv P₁ R R' hRR'
    have hblock_add : P₁.rank + N_bot.rank ≤ N₂.rank := by
      have h := block_lower_zero_rank_add_le N₂ I c₀ hN₂_zero_bot_c₀
      have h' : P₂.rank + N_bot.rank ≤ N₂.rank := h
      omega

    rw [← hN₂_PT, ← hN₂_rank]
    calc (partialTransposeB N₂).rank
        ≤ k₁ * P₁.rank + (schmidtRank M - k₁) * N₂.rank + k₁ * N_bot.rank := by omega
      _ = k₁ * (P₁.rank + N_bot.rank) + (schmidtRank M - k₁) * N₂.rank := by ring
      _ ≤ k₁ * N₂.rank + (schmidtRank M - k₁) * N₂.rank :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k₁ hblock_add) _
      _ = schmidtRank M * N₂.rank := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hk₁_le_K]

/-- **Unconditional Partial-Transpose Rank Inequality:**
`rank (M^{Γ_B}) ≤ Sr(M) * rank M` for every finite-dimensional bipartite complex matrix `M`. -/
@[category API, AMS 15 81]
theorem partialTranspose_rank_le {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (M : Matrix (A × B) (C × D) ℂ) :
    (partialTransposeB M).rank ≤ schmidtRank M * M.rank :=
  partialTranspose_rank_le_type0 (schmidtRank M + Fintype.card A) M rfl

end MainPartialTransposeProof

/-! ### Part 5: Unconditional Theorems for Open Quantum Problem #41 -/

section FinalTheorems

/-- **Open Quantum Problem #41 (Unconditional, `r_BC ≤ r_AB * r_AC`):**
Every tripartite density matrix `ρ_ABC` satisfies `r(ρ_BC) ≤ r(ρ_AB) * r(ρ_AC)`. -/
@[category research solved, AMS 15 81 94]
theorem open_quantum_problem_41 {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ) :
    (partialTraceA ρ).rank ≤ (partialTraceC ρ).rank * (partialTraceB ρ).rank :=
  tripartite_rank_of_partialTranspose_bound
    (fun M => partialTranspose_rank_le M) ρ hρ.1

/-- **Open Quantum Problem #41 (Canonical Statement, `r_AB ≤ r_AC * r_BC`):**
Obtained by cyclic permutation of subsystems `(A, B, C) ↦ (C, A, B)`. -/
@[category research solved, AMS 15 81 94]
theorem open_quantum_problem_41_ab {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ) :
    (partialTraceC ρ).rank ≤ (partialTraceB ρ).rank * (partialTraceA ρ).rank := by
  let e : (C × A × B) ≃ (A × B × C) :=
    { toFun := fun cab => (cab.2.1, cab.2.2, cab.1)
      invFun := fun abc => (abc.2.2, abc.1, abc.2.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let ρ' : Matrix (C × A × B) (C × A × B) ℂ := ρ.submatrix e e
  have hρ'_psd : ρ'.PosSemidef := hρ.1.submatrix e
  have hρ'_tr : ρ'.trace = 1 := by
    rw [← hρ.2]
    unfold Matrix.trace Matrix.diag
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hmain := open_quantum_problem_41 ρ' ⟨hρ'_psd, hρ'_tr⟩
  have hA : partialTraceA ρ' = partialTraceC ρ := by
    ext ⟨a, b⟩ ⟨a', b'⟩; rfl
  have hB : partialTraceB ρ' = (partialTraceA ρ).submatrix (Equiv.prodComm C B) (Equiv.prodComm C B) := by
    ext ⟨c, b⟩ ⟨c', b'⟩; rfl
  have hC : partialTraceC ρ' = (partialTraceB ρ).submatrix (Equiv.prodComm C A) (Equiv.prodComm C A) := by
    ext ⟨c, a⟩ ⟨c', a'⟩; rfl
  rw [hA, hB, hC, rank_submatrix_equiv', rank_submatrix_equiv'] at hmain
  exact hmain

/-- **0-Rényi Entropy Subadditivity (`S_0(AB) ≤ S_0(AC) + S_0(BC)`):** -/
@[category research solved, AMS 15 81 94]
theorem open_quantum_problem_41_renyi0 {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : IsDensityMatrix ρ)
    (hAB : 0 < (partialTraceC ρ).rank)
    (hAC : 0 < (partialTraceB ρ).rank)
    (hBC : 0 < (partialTraceA ρ).rank) :
    Real.log (partialTraceC ρ).rank ≤
      Real.log (partialTraceB ρ).rank + Real.log (partialTraceA ρ).rank := by
  have hrank := open_quantum_problem_41_ab ρ hρ
  have hcast : ((partialTraceC ρ).rank : ℝ) ≤
      ((partialTraceB ρ).rank : ℝ) * ((partialTraceA ρ).rank : ℝ) := by
    exact_mod_cast hrank
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) hcast

end FinalTheorems

end
end OpenQuantumProblem41
