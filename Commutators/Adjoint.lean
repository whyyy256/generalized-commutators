module

public import Commutators.Joint
public import Commutators.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Ordered relations and standard polynomials under a bilinear adjoint. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d l m : ℕ} {A B : Fin l → Mat K d} {D : Mat K d}

theorem word_reverse (A : Fin l → Mat K d) :
    (word A)ᵀ = word (fun i => (A i.rev)ᵀ) := by
  induction l with
  | zero => simp [word]
  | succ l ih =>
    rw [word_cons,transpose_mul,ih]
    conv =>
      rhs
      rw [word,List.ofFn_succ',List.concat_eq_append,List.prod_append]
    simp [word,Fin.rev_castSucc]

def reverseForm (c : (Fin m → Fin l) → K) (w : Fin m → Fin l) :=
  c (w ∘ Fin.rev)

theorem reverse_eval (A : Fin l → Mat K d) (c : (Fin m → Fin l) → K) :
    (form A c)ᵀ = form (fun i => (A i)ᵀ) (reverseForm c) := by
  let e : (Fin m → Fin l) ≃ (Fin m → Fin l) :=
    ⟨(· ∘ Fin.rev),(· ∘ Fin.rev),by intro w; ext; simp,by intro w; ext; simp⟩
  rw [form,transpose_sum,form]
  apply Fintype.sum_equiv e
  intro w
  rw [transpose_smul,word_reverse]
  simp [e,reverseForm,Function.comp_def]

theorem reverse_relation (hs : ∀ i, (A i)ᵀ = A i)
    {c : (Fin m → Fin l) → K} (hc : form A c = 0) : form A (reverseForm c) = 0 := by
  have e := reverse_eval A c
  rwa [hc,transpose_zero,funext hs,eq_comm] at e

private theorem move_word (h : ∀ i, A i * D = D * B i) :
    word A * D = D * word B := by
  induction l with
  | zero => simp [word]
  | succ n ih =>
    rw [word_cons,word_cons B,mul_assoc,ih (A := fun i => A i.succ)
      (B := fun i => B i.succ) (fun i => h i.succ),← mul_assoc,h,mul_assoc]

theorem move_alt (h : ∀ i, A i * D = D * B i) :
    alt K l A * D = D * alt K l B := by
  rw [expansion,expansion,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def,smul_mul_assoc,mul_smul_comm,Units.smul_def,
    move_word (A:=A ∘ σ) (B:=B ∘ σ) (fun i => h (σ i))]

theorem adjoint_alt (P : Mat K l)
    (h : ∀ i, (A i)ᵀ * D = D * ∑ j, P i j • A j) :
    (alt K l A)ᵀ * D = ((-1 : K)^(l.choose 2)*P.det) • (D * alt K l A) := by
  have t := move_alt (A:=fun i => (A i)ᵀ) (B:=fun i => ∑ j, P i j • A j) h
  rw [transpose_exact,change_generators,Units.smul_def,smul_mul_assoc,
    ← Int.cast_smul_eq_zsmul K,mul_smul_comm] at t
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,Int.cast_pow,Int.cast_neg,
    Int.cast_one] at t
  rw [mul_smul,← t,← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem adjoint_even [NeZero (2 : K)] (P : Mat K l)
    (h : ∀ i, (A i)ᵀ * D = D * ∑ j, P i j • A j)
    (hs : (-1 : K)^(l.choose 2)*P.det = -1)
    (hu : IsUnit D) (hc : IsUnit (alt K l A)) : Even d := by
  have t := congrArg Matrix.det (adjoint_alt P h)
  rw [hs,neg_one_smul,det_mul,det_transpose,det_neg,det_mul,Fintype.card_fin,mul_comm _ D.det] at t
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow,neg_one_mul] at t
  have nz := mul_ne_zero ((isUnit_iff_isUnit_det _).mp hu).ne_zero
    ((isUnit_iff_isUnit_det _).mp hc).ne_zero
  exact mul_ne_zero (NeZero.ne (2:K)) nz (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact t)

theorem symmetric_even [NeZero (2 : K)] (hs : ∀ i, (A i)ᵀ = A i)
    (hl : l % 4 = 2 ∨ l % 4 = 3) (hc : IsUnit (alt K l A)) : Even d := by
  have odd : Odd (l.choose 2) := by
    rw [Nat.choose_two_right]
    let k := l / 4
    rcases hl with h|h
    · have e : l = 4*k+2 := by unfold k; omega
      rw [e,show 4*k+2-1 = 4*k+1 by omega]
      refine ⟨4*k*k+3*k,?_⟩
      rw [show (4*k+2)*(4*k+1) = (2*(4*k*k+3*k)+1)*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    · have e : l = 4*k+3 := by unfold k; omega
      rw [e,show 4*k+3-1 = 4*k+2 by omega]
      refine ⟨4*k*k+5*k+1,?_⟩
      rw [show (4*k+3)*(4*k+2) = (2*(4*k*k+5*k+1)+1)*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact adjoint_even (D:=1) (1 : Mat K l) (A:=A) (by intro i; simp [hs,Matrix.one_apply])
    (by simp [odd.neg_one_pow]) isUnit_one hc

theorem involution_coefficients (P : Mat K l) (τ : Mat K d →ₗ[K] Mat K d)
    (hτ : Function.Involutive τ) (hA : LinearIndependent K A)
    (h : ∀ i, τ (A i) = ∑ j, P i j • A j) : P*P = 1 := by
  ext i j
  have id : ∑ k, ((P*P) i k - (1 : Mat K l) i k) • A k = 0 := by
    simp only [Matrix.mul_apply,sub_smul,Finset.sum_sub_distrib,Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum,← h,← map_smul,← map_sum]
    simp [Matrix.one_apply,hτ (A i)]
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hA _ id) j)

section Two
open Equiv

private theorem sign_trivial (h2 : (2:K) = 0) (z : ℤˣ) (x : K) : z • x = x := by
  have h : (-1:K) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [← one_add_one_eq_two] at h2; exact h2)
  rcases Int.units_eq_one_or z with h'|h' <;>
    simp [h',Units.smul_def,← Int.cast_smul_eq_zsmul K,smul_eq_mul,h]

theorem symmetric_diagonal (h2 : (2:K) = 0) (hl : 2 ≤ l)
    (hs : ∀ i, (A i)ᵀ = A i) (j : Fin d) : alt K l A j j = 0 := by
  rw [expansion,Matrix.sum_apply]
  simp only [Matrix.smul_apply,sign_trivial h2]
  apply Finset.sum_ninvolution (fun σ => σ * Fin.revPerm)
  · intro σ
    have t := word_reverse (A ∘ σ)
    simp only [Function.comp_apply,hs] at t
    change word (A ∘ σ) j j + word (fun i => A (σ i.rev)) j j = 0
    rw [← t,transpose_apply,← two_mul,h2,zero_mul]
  · intro σ _ eq
    let i : Fin l := ⟨0,by omega⟩
    have e : i.rev = i := σ.injective (DFunLike.congr_fun eq i)
    have v := congrArg Fin.val e
    rw [Fin.val_rev] at v
    dsimp [i] at v
    omega
  · exact fun _ => Finset.mem_univ _
  · intro σ; ext i; simp

theorem alternating_even (h2 : (2:K) = 0) {M : Mat K d} (hs : Mᵀ = M)
    (hz : ∀ i, M i i = 0) (hu : IsUnit M) : Even d := by
  by_contra hn
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hn
  apply ((isUnit_iff_isUnit_det M).mp hu).ne_zero
  rw [det_apply]
  simp only [sign_trivial h2]
  apply Finset.sum_ninvolution Inv.inv
  · intro σ
    have e : ∏ i, M (σ⁻¹ i) i = ∏ i, M (σ i) i := by
      rw [← Equiv.prod_comp σ (fun i => M (σ⁻¹ i) i)]
      apply Finset.prod_congr rfl
      intro i _
      rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
      exact congrArg (fun N : Mat K d => N (σ i) i) hs
    rw [e,← two_mul,h2,zero_mul]
  · intro σ nz fix
    have t : ∑ _ : Fin d, (1:K) = 0 := by
      apply Finset.sum_ninvolution σ
      · intro _; rw [one_add_one_eq_two,h2]
      · intro i _ f
        exact nz (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [f,hz]))
      · exact fun _ => Finset.mem_univ _
      · intro i; exact (congrArg (fun τ : Perm (Fin d) => τ (σ i)) fix.symm).trans
          (σ.symm_apply_apply i)
    simp [hk,h2] at t
  · exact fun _ => Finset.mem_univ _
  · exact inv_inv

end Two
/-- Restrict a symmetric matrix to indices of a basis of its columns. -/
theorem principal_unit {M : Mat K d} (hs : Mᵀ = M) :
    ∃ f : Fin M.rank → Fin d, IsUnit (M.submatrix f f) := by
  classical
  obtain ⟨S,sub,sp,li⟩ := exists_linearIndependent K (Set.range M.col)
  let _ := ((Set.finite_range M.col).subset sub).fintype
  have card : Fintype.card S = M.rank := by
    rw [← finrank_span_eq_card li,Subtype.range_coe,sp,finrank_span_range_col]
  let e := (Fintype.equivFinOfCardEq card).symm
  choose f hf using fun j => sub (e j).property
  let B := M.submatrix id f
  have cols : B.col = Subtype.val ∘ e := funext hf
  have inj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff.mpr (by rw [cols]; exact li.comp e e.injective)
  have gen (j : Fin d) : M.col j ∈ B.mulVecLin.range := by
    rw [range_mulVecLin,cols,Set.range_comp,e.surjective.range_eq,Set.image_univ,
      Subtype.range_coe,sp]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose v hv using gen
  let P := Matrix.of fun i j => v j i
  have eq : B*P = M := by
    ext i j
    exact congrFun (hv j) i
  have eq' : B = Pᵀ * M.submatrix f f := by
    have ht : Pᵀ * Bᵀ = M := by rw [← transpose_mul,eq,hs]
    have hr := congrArg (fun N : Mat K d => N.submatrix id f) ht.symm
    rw [transpose_submatrix,hs] at hr
    exact hr
  refine ⟨f,Matrix.mulVec_injective_iff_isUnit.mp ?_⟩
  intro x y h
  apply inj
  rw [eq',← mulVec_mulVec,← mulVec_mulVec,h]

theorem symmetric_rank_two (h2 : (2:K) = 0) (hl : 2 ≤ l)
    (hs : ∀ i, (A i)ᵀ = A i) : Even (alt K l A).rank := by
  have e : (alt K l A)ᵀ = alt K l A := by
    have t := transpose_exact K l d A
    rw [funext hs] at t
    ext i j
    exact ((congrArg (fun N : Mat K d => N i j) t).trans (sign_trivial h2 _ _)).symm
  obtain ⟨f,hu⟩ := principal_unit e
  exact alternating_even h2 (by rw [transpose_submatrix,e])
    (fun i => symmetric_diagonal h2 hl hs (f i)) hu

theorem symmetric_even_two (h2 : (2:K) = 0) (hl : 2 ≤ l)
    (hs : ∀ i, (A i)ᵀ = A i) (hu : IsUnit (alt K l A)) : Even d := by
  simpa only [rank_of_isUnit _ hu,Fintype.card_fin] using symmetric_rank_two h2 hl hs

theorem adjoint_charpoly (P : Mat K l) (hu : IsUnit D)
    (h : ∀ i, (A i)ᵀ * D = D * ∑ j, P i j • A j) :
    (alt K l A).charpoly =
      (((-1 : K)^(l.choose 2)*P.det) • alt K l A).charpoly := by
  let r := (-1 : K)^(l.choose 2)*P.det
  have t := adjoint_alt P h
  rw [← mul_smul_comm] at t
  have e : (alt K l A)ᵀ = D * (r • alt K l A) * D⁻¹ := by
    rw [← t,mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),mul_one]
  rw [← charpoly_transpose,e]
  exact charpoly_units_conj hu.unit _

end GC
