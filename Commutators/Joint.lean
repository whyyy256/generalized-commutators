module

public import Commutators.Rank
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The common image and common kernel bounds for arbitrary subspaces. -/
@[expose] public noncomputable section
open Matrix Module
namespace GC
variable {K : Type*} [Field K] {d l : ℕ}

theorem transpose_exact (K : Type*) [Field K] (l d : ℕ) (A : Fin l → Mat K d) :
    alt K l (fun i => (A i)ᵀ) = (-1 : ℤˣ)^(l.choose 2) • (alt K l A)ᵀ := by
  induction l with
  | zero => simp [expansion,word]
  | succ l hz =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm l (l.choose 2),pow_add,
      left_expansion,mul_smul,← transpose_smul, right_expansion,transpose_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transpose_mul,cof,cof,transpose_smul]
    change (A i)ᵀ * (_ • alt K l (fun j => (rest A i j)ᵀ)) = _
    rw [hz,Units.smul_def,Units.smul_def,Units.smul_def,mul_smul_comm,mul_smul_comm,
      mul_smul_comm,smul_comm,Units.smul_def]

theorem transpose_sign (K : Type*) [Field K] (l d : ℕ) :
    ∃ z : ℤˣ, ∀ A : Fin l → Mat K d, alt K l (fun i => (A i)ᵀ) = z • (alt K l A)ᵀ :=
  ⟨_,transpose_exact K l d⟩

private theorem rank_scale (X : Mat K d) (a : K) : (a • X).rank ≤ X.rank := by
  simpa only [smul_mul_assoc,one_mul] using rank_mul_le_right (a • (1 : Mat K d)) X

theorem kernel_bound (A : Fin l → Mat K d) (N : Submodule K (Fin d → K))
    (S : Finset (Fin l)) (hS : ∃ i, i ∉ S) (hN : ∀ i ∉ S, ∀ x ∈ N, A i *ᵥ x = 0) :
    (alt K l A).rank ≤ 2 ^ S.card * (d - finrank K N) := by
  let D := dotProductEquiv K (Fin d)
  let U := N.dualAnnihilator.map D.symm.toLinearMap
  have hu : finrank K U ≤ d - finrank K N := by
    have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq N
    rw [finrank_pi,Fintype.card_fin] at ht
    exact (Submodule.finrank_map_le _ _).trans (by omega)
  have h (i) (hi : i ∉ S) (x) : (A i)ᵀ *ᵥ x ∈ U := by
    refine ⟨D _,(Submodule.mem_dualAnnihilator _).mpr ?_,D.symm_apply_apply _⟩
    intro y hy
    change ((A i)ᵀ *ᵥ x) ⬝ᵥ y = 0
    rw [mulVec_transpose,← dotProduct_mulVec,hN i hi _ hy,dotProduct_zero]
  have ht := rank_bound (fun i => (A i)ᵀ) U S hS h
  obtain ⟨z,hz⟩ := transpose_sign K l d
  have he : (alt K l A)ᵀ = (↑(↑z⁻¹ : ℤ) : K) • alt K l (fun i => (A i)ᵀ) := by
    rw [hz,Int.cast_smul_eq_zsmul,← Units.smul_def,inv_smul_smul]
  rw [← rank_transpose,he]
  exact (rank_scale _ _).trans (ht.trans (Nat.mul_le_mul_left _ hu))

private def coords (U : Submodule K (Mat K d)) :=
  U.subtype ∘ (finBasis K U)

private theorem coords_span (U : Submodule K (Mat K d)) :
    Submodule.span K (Set.range (coords U)) = U := by
  rw [coords,Set.range_comp,← Submodule.map_span,Module.Basis.span_eq,
    Submodule.map_top,Submodule.range_subtype]

/-- Pick a list of generators adapted to U. Only the complementary entries
have to be counted in the powerset argument. -/
private theorem adapted (A : Fin l → Mat K d) (U : Submodule K (Mat K d))
    (ha : alt K l A ≠ 0) (hu : U ≤ Submodule.span K (Set.range A)) (hp : 0 < finrank K U) :
    ∃ (B : Fin l → Mat K d) (S : Finset (Fin l)), (∃ i, i ∉ S) ∧
      S.card = l - finrank K U ∧ (∀ i ∉ S, B i ∈ U) ∧ (alt K l A).rank ≤ (alt K l B).rank := by
  let W := Submodule.span K (Set.range A)
  obtain ⟨T,hT⟩ := U.exists_isCompl
  let V := T ⊓ W
  have hW : U ⊔ V = W := by
    rw [show V = T ⊓ W from rfl,← sup_inf_assoc_of_le T hu,hT.sup_eq_top,top_inf_eq]
  have hV : U ⊓ V = ⊥ := by rw [show V = T ⊓ W from rfl,← inf_assoc,hT.inf_eq_bot,bot_inf_eq]
  have hl : finrank K U + finrank K V = l := by
    have h := U.finrank_sup_add_finrank_inf_eq V
    have e : finrank K W = l := (finrank_span_eq_card (independent ha)).trans (Fintype.card_fin _)
    rw [hW,hV,e] at h
    simpa using h.symm
  let f : Fin (finrank K U) ⊕ Fin (finrank K V) ≃ Fin l :=
    Fintype.equivFinOfCardEq (by simp [hl])
  let B := Sum.elim (coords U) (coords V) ∘ f.symm
  let S := Finset.univ.image (fun j => f (.inr j))
  have hB : Submodule.span K (Set.range B) = W := by
    rw [show B = _ ∘ f.symm from rfl,Set.range_comp,f.symm.surjective.range_eq,Set.image_univ,
      Set.Sum.elim_range,Submodule.span_union,coords_span,coords_span,hW]
  refine ⟨B,S,⟨f (.inl ⟨0,hp⟩),by simp [S]⟩,?_,?_,?_⟩
  · unfold S
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (f.injective h)),
      Finset.card_univ,Fintype.card_fin]
    omega
  · intro i hi
    obtain ⟨j,rfl⟩ := f.surjective i
    cases j with
    | inl j => simp [B,coords]
    | inr j => exact False.elim (hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  · have h (i) : ∃ c : Fin l → K, ∑ j, c j • B j = A i := by
      apply (Submodule.mem_span_range_iff_exists_fun K).mp
      rw [hB]
      exact Submodule.subset_span ⟨i,rfl⟩
    choose c hc using h
    let P := Matrix.of c
    have e : A = fun i => ∑ j, P i j • B j := (funext hc).symm
    rw [e,change_generators]
    exact rank_scale _ _

/-- Article 4, Theorem 2. I can be the sum of all images of matrices in U
and N the intersection of their kernels, or any weaker pair of bounds. -/
theorem joint_rank (A : Fin l → Mat K d) (U : Submodule K (Mat K d))
    (hu : U ≤ Submodule.span K (Set.range A)) (hp : 0 < finrank K U)
    (I N : Submodule K (Fin d → K)) (hi : ∀ X ∈ U, ∀ x, X *ᵥ x ∈ I)
    (hn : ∀ X ∈ U, ∀ x ∈ N, X *ᵥ x = 0) :
    (alt K l A).rank ≤ 2^(l - finrank K U) * min (finrank K I) (d - finrank K N) := by
  by_cases ha : alt K l A = 0
  · simp [ha]
  obtain ⟨B,S,hs,hc,hb,hr⟩ := adapted A U ha hu hp
  rw [← hc,mul_min_of_nonneg _ _ (Nat.zero_le _)]
  exact hr.trans (le_min (rank_bound B I S hs fun i e => hi _ (hb i e))
    (kernel_bound B N S hs fun i e => hn _ (hb i e)))

end GC
