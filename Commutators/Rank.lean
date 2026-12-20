module

public import Commutators.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The 2^k bound. Work backwards from the last factor. As soon as the
remaining letters all lie in S, only their subset (not its order) matters. -/
@[expose] public noncomputable section
open Matrix Equiv Module
namespace GC
variable {K : Type*} [Field K] {l n d : ℕ}

def piece (A : Fin l → Mat K d) (U : Submodule K (Fin d → K)) (J : Finset (Fin l)) :=
  U.map (alt K J.card (A ∘ J.orderEmbOfFin rfl)).mulVecLin

def cover (A : Fin l → Mat K d) (U : Submodule K (Fin d → K)) (S : Finset (Fin l)) :=
  S.powerset.sup (piece A U)

private theorem sign_mem {U : Submodule K (Fin d → K)} (u : ℤˣ) (x : Fin d → K) :
    u • x ∈ U ↔ x ∈ U := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h, Units.smul_def]

theorem subset_mem (A : Fin l → Mat K d) (U : Submodule K (Fin d → K))
    (S : Finset (Fin l)) (f : Fin n → Fin l) (hf : ∀ i, f i ∈ S)
    (x : Fin d → K) (hx : x ∈ U) :
    alt K n (A ∘ f) *ᵥ x ∈ cover A U S := by
  by_cases hi : Function.Injective f
  · let J := Finset.univ.image f
    have hj : J.card = n := by simp [J, Finset.card_image_of_injective _ hi]
    have hs : J ∈ S.powerset := Finset.mem_powerset.mpr (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact hf i)
    apply (Finset.le_sup (f := piece A U) hs : piece A U J ≤ cover A U S)
    suffices ∀ (T : Finset (Fin l)) (hT : T.card = n), (∀ i, f i ∈ T) →
        alt K n (A ∘ f) *ᵥ x ∈ piece A U T from this J hj (by simp [J])
    intro T hT ht
    clear hs hj J hf
    subst n
    let e := T.orderIsoOfFin rfl
    let g : Fin T.card → Fin T.card := fun i => e.symm ⟨f i, ht i⟩
    have hg : Function.Injective g := fun i j h =>
      hi (congrArg Subtype.val (e.symm.injective h))
    let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have he : A ∘ f = (A ∘ T.orderEmbOfFin rfl) ∘ σ := by
      funext i
      change A (f i) = A (e (e.symm ⟨f i, ht i⟩)).val
      simp
    rw [he, AlternatingMap.map_perm, Matrix.smul_mulVec, sign_mem]
    exact ⟨x, hx, rfl⟩
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hij,hne⟩ := hi
    rw [(alt K n).map_eq_zero_of_eq _ (congrArg A hij) hne, zero_mulVec]
    exact Submodule.zero_mem _

theorem cover_mem (A : Fin l → Mat K d) (U : Submodule K (Fin d → K))
    (S : Finset (Fin l)) (hU : ∀ i ∉ S, ∀ x, A i *ᵥ x ∈ U)
    (f : Fin n → Fin l) (hf : ∃ i, f i ∉ S) (x : Fin d → K) :
    alt K n (A ∘ f) *ᵥ x ∈ cover A U S := by
  induction n generalizing x with
  | zero => obtain ⟨i,_⟩ := hf; exact Fin.elim0 i
  | succ n ih =>
    rw [← sign_mem ((-1 : ℤˣ)^n), ← Matrix.smul_mulVec, right_expansion, Matrix.sum_mulVec]
    apply Submodule.sum_mem
    intro i _
    let g : Fin n → Fin l := fun j => f (swap 0 i j.succ)
    rw [← mulVec_mulVec, cof, Matrix.smul_mulVec, sign_mem]
    change alt K n (A ∘ g) *ᵥ (A (f i) *ᵥ x) ∈ _
    by_cases hg : ∃ j, g j ∉ S
    · exact ih g hg _
    push Not at hg
    apply subset_mem A U S g hg
    obtain ⟨k,hk⟩ := hf
    have he : k = i := by
      by_contra h
      have h0 : swap 0 i k ≠ 0 := by
        intro e
        exact h ((swap 0 i).injective (e.trans (swap_apply_right 0 i).symm))
      obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero h0
      apply hk
      simpa [g, hj] using hg j
    subst k
    exact hU _ hk x

/-- The matrices outside S may have any common image bound U. -/
theorem rank_bound (A : Fin l → Mat K d) (U : Submodule K (Fin d → K))
    (S : Finset (Fin l)) (hS : ∃ i, i ∉ S) (hU : ∀ i ∉ S, ∀ x, A i *ᵥ x ∈ U) :
    (alt K l A).rank ≤ 2 ^ S.card * finrank K U := by
  have h : (alt K l A).mulVecLin.range ≤ cover A U S := by
    rintro _ ⟨x,rfl⟩
    exact cover_mem A U S hU id hS x
  rw [← finrank_range_mulVecLin]
  refine (Submodule.finrank_mono h).trans ?_
  rw [← Finset.card_powerset]
  unfold cover
  generalize S.powerset = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add (Submodule.finrank_map_le _ U) ih)

theorem rank_span (A : Fin l → Mat K d) (hu : IsUnit (alt K l A))
    {X : Mat K d} (hx : X ∈ Submodule.span K (Set.range A)) (hne : X ≠ 0) :
    d ≤ 2^(l-1) * X.rank := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hne (by rw [← hc]; simp [h])
  let I : Mat K l := 1
  let P := I.updateRow i (∑ j, c j • I j)
  let B := fun k => ∑ j, P k j • A j
  have hP : P.det = c i := by simp [P, det_updateRow_sum, I]
  have hb : B i = X := by
    simpa [B, P, I, Matrix.one_apply, Finset.sum_apply, ite_mul] using hc
  have hr := rank_bound B X.mulVecLin.range ({i}ᶜ) ⟨i, by simp⟩ (by
    intro j hj x
    have e : j = i := by simpa using hj
    subst j; rw [hb]; exact ⟨x, rfl⟩)
  have hub : IsUnit (alt K l B) := by
    unfold B
    rw [change_generators, hP, isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hi) ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  simpa [rank_of_isUnit _ hub, Finset.card_compl, finrank_range_mulVecLin] using hr

end GC
