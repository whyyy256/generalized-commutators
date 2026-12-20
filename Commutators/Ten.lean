module

public import Commutators.Paths

/-! The ten-dimensional example of Article 9.
The basis is ordered u₀,u₁,u₂,v₀,v₁,v₂,w₂,w₃,w₄,w₅. -/
@[expose] public noncomputable section
open Matrix Module
namespace GC.Ten
open Paths

def edges : Fin 6 → Row 10 :=
  ![![some 9,none,none,none,none,some 2,some 4,none,none,none],
    ![none,some 9,none,some 0,none,none,some 5,none,none,none],
    ![none,none,some 9,none,some 1,none,some 3,none,none,none],
    ![none,none,none,none,none,none,none,some 6,none,none],
    ![none,none,none,none,none,none,none,none,some 7,none],
    ![none,none,none,none,none,none,none,none,none,some 8]]

def grade : Fin 10 → Fin 6 := ![0,0,0,1,1,1,2,3,4,5]
def diag : Fin 10 → ℤ := ![1,1,1,-1,-1,-1,3,-3,3,-3]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem certificate : ∀ i j, signed edges i j = if i = j then diag i else 0 := by
  decide +kernel

/-- For row i and column j in the same block, one product giving Eᵢⱼ.
Only the 22 allowed pairs are used. -/
def route (i j : Fin 10) : Fin 6 → Fin 6 :=
  match i.val, j.val with
  | 0, 1 => ![0,5,4,3,0,2]
  | 0, 2 => ![0,5,4,3,1,0]
  | 0, 0 => ![0,5,4,3,2,1]
  | 1, 1 => ![1,5,4,3,0,2]
  | 1, 2 => ![1,5,4,3,1,0]
  | 1, 0 => ![1,5,4,3,2,1]
  | 2, 1 => ![2,5,4,3,0,2]
  | 2, 2 => ![2,5,4,3,1,0]
  | 2, 0 => ![2,5,4,3,2,1]
  | 3, 4 => ![1,0,5,4,3,0]
  | 3, 5 => ![1,0,5,4,3,1]
  | 3, 3 => ![1,0,5,4,3,2]
  | 4, 4 => ![2,1,5,4,3,0]
  | 4, 5 => ![2,1,5,4,3,1]
  | 4, 3 => ![2,1,5,4,3,2]
  | 5, 4 => ![0,2,5,4,3,0]
  | 5, 5 => ![0,2,5,4,3,1]
  | 5, 3 => ![0,2,5,4,3,2]
  | 6, 6 => ![2,1,0,5,4,3]
  | 7, 7 => ![3,2,1,0,5,4]
  | 8, 8 => ![4,3,2,1,0,5]
  | 9, 9 => ![5,4,3,2,1,0]
  | _, _ => fun _ => 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem paths : ∀ i j, grade i = grade j → ∀ k,
    walk (edges ∘ route i j) k = if k = i then some j else none := by
  decide +kernel

def family (K : Type*) [Field K] := mat K ∘ edges

theorem value (K : Type*) [Field K] :
    alt K 6 (family K) = diagonal (fun i => (diag i : K)) := by
  ext i j
  rw [family,signed_eq,certificate,diagonal_apply]
  simp

theorem invertible (K : Type*) [Field K] [CharZero K] : IsUnit (alt K 6 (family K)) := by
  rw [value,isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero,Finset.prod_ne_zero_iff]
  intro i _
  exact_mod_cast (show diag i ≠ 0 from (by decide : ∀ j, diag j ≠ 0) i)

theorem homogeneous (K : Type*) [Field K] (k : Fin 6) :
    family K k ∈ block grade 1 K := by
  have e : ∀ a i j, edges a i = some j → grade i = grade j + 1 := by decide +kernel
  intro i j h
  simp [family,mat,mt (e k i j) h]

theorem units_mem (K : Type*) [Field K] (i j) (h : grade i = grade j) :
    single i j (1 : K) ∈ words (family K) 6 := by
  apply Submodule.subset_span
  refine ⟨route i j,?_⟩
  change word (mat K ∘ (edges ∘ route i j)) = _
  rw [walk_eq]
  ext x y
  simp only [mat,Matrix.of_apply,paths i j h,single_apply]
  by_cases hx : x = i
  · simp [hx]
  · simp [hx,Ne.symm hx]

theorem six (K : Type*) [Field K] : words (family K) 6 = block grade 0 K := by
  have e : (6 : ℕ) • (1 : Fin 6) = 0 := by decide
  refine le_antisymm (by rw [← e]; exact words_block _ _ (homogeneous K) 6) ?_
  intro X hx
  rw [matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  by_cases h : grade i = grade j
  · simpa using (words (family K) 6).smul_mem (X i j) (units_mem K i j h)
  rw [hx i j (by simpa using h)]
  simp

private theorem propagate {K : Type*} [Field K] {l : ℕ} (hl : 0 < l) (A : Fin l → Mat K 10)
    (h : ∀ k, A k ∈ block grade 1 K) (u : IsUnit (alt K l A))
    (hw : words A 6 = block grade 0 K) (m : ℕ) (hm : 6 ≤ m) :
    words A m = block grade (m • (1 : Fin 6)) K := by
  cases l with
  | zero => omega
  | succ n =>
    refine full_after grade 1 h u (m := 6) ?_ hm
    rw [show (6 : ℕ) • (1 : Fin 6) = 0 by decide]
    exact hw

theorem all_lengths (K : Type*) [Field K] [CharZero K] (m : ℕ) (hm : 6 ≤ m) :
    words (family K) m = block grade (m • (1 : Fin 6)) K :=
  propagate (l := 6) (by decide) (family K) (homogeneous K) (invertible K) (six K) m hm

/-- The dimensions in the 32nd-degree example. This counts matrix
coordinates, independently of the geometric question about generic fibres. -/
theorem dimensions (K : Type*) [Field K] [CharZero K] :
    finrank K (block grade 0 K) = 22 ∧ finrank K (block grade 1 K) = 18 ∧
    finrank K (words (family K) 32) = 14 := by
  rw [all_lengths K 32 (by decide),block_dim,block_dim,block_dim]
  decide +kernel

end GC.Ten
