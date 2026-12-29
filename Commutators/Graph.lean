module

public import Commutators.Lengths

/-! The support graph in a simple eigenbasis. We distinguish reachability
in the unital algebra from paths of exactly m steps. -/
@[expose] public noncomputable section
open Matrix Module Relation
namespace GC.Graph
variable {K : Type*} [Field K] {l d : ℕ} (A : Fin l → Mat K d)

def arrow (i j : Fin d) := ∃ k, A k j i ≠ 0
def reach := ReflTransGen (arrow A)
def path : ℕ → Fin d → Fin d → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ k, path n i k ∧ arrow A k j

def alg := Algebra.adjoin K (Set.range A)

theorem input (i) : A i ∈ alg A := Algebra.subset_adjoin ⟨i,rfl⟩

theorem alt_in : alt K l A ∈ alg A := by
  rw [expansion]
  apply Subalgebra.sum_mem
  intro σ _
  have h : word (A ∘ σ) ∈ alg A := by
    apply Subalgebra.list_prod_mem
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact input A _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
  · simpa [e,Units.smul_def] using h
  · simpa [e,Units.smul_def] using (alg A).neg_mem h

variable {A}
theorem projector {r : Fin d → K} (hr : Function.Injective r)
    (hc : alt K l A = diagonal r) (i : Fin d) : single i i (1 : K) ∈ alg A := by
  classical
  have cut (s : Finset (Fin d)) (hi : i ∉ s) :
      ∃ f : Fin d → K, diagonal f ∈ alg A ∧ f i = 1 ∧ ∀ k ∈ s, f k = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,by rw [diagonal_one]; exact (alg A).one_mem,rfl,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨f,hf,fi,fs⟩ := ih (by simp at hi; exact hi.2)
      have hij : r i - r j ≠ 0 := sub_ne_zero.mpr (hr.ne (by simp at hi; exact hi.1))
      have hd : diagonal (fun k => r k - r j) ∈ alg A := by
        have h := (alg A).sub_mem (alt_in A) ((alg A).smul_mem (alg A).one_mem (r j))
        rw [hc,← diagonal_one,← diagonal_smul,diagonal_sub] at h
        simpa using h
      have h := (alg A).smul_mem ((alg A).mul_mem hf hd) (r i-r j)⁻¹
      rw [diagonal_mul_diagonal,← diagonal_smul] at h
      refine ⟨_,h,by simp [fi,hij],?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · simp
      · simp [fs _ hk]
  have he (f : Fin d → K) (hf : diagonal f ∈ alg A) (fi : f i = 1)
      (fs : ∀ k ∈ Finset.univ.erase i, f k = 0) : single i i (1 : K) ∈ alg A := by
    convert hf using 1
    ext j k
    by_cases e : j = i
    · subst j; simp [single_apply,diagonal_apply,fi]
    · simp [diagonal_apply,fs j (by simp [e]),Ne.symm e]
  rcases cut (Finset.univ.erase i) (by simp) with ⟨f,hf,fi,fs⟩
  exact he f hf fi fs

theorem unit_of_arrow {i j : Fin d} (p : ∀ i, single i i (1 : K) ∈ alg A)
    (e : arrow A i j) : single j i (1 : K) ∈ alg A := by
  obtain ⟨k,hk⟩ := e
  have h := (alg A).smul_mem ((alg A).mul_mem ((alg A).mul_mem (p j) (input A k)) (p i))
    (A k j i)⁻¹
  convert h using 1
  ext a b
  simp [single_apply,mul_ite,hk]

theorem unit_of_reach {i j : Fin d} (p : ∀ i, single i i (1 : K) ∈ alg A)
    (e : reach A i j) : single j i (1 : K) ∈ alg A := by
  induction e with
  | refl => exact p _
  | tail _ ha ih =>
    simpa [single_mul_single_same] using (alg A).mul_mem (unit_of_arrow p ha) ih

def shape (K : Type*) [Field K] (R : Fin d → Fin d → Prop) : Submodule K (Mat K d) where
  carrier := {M | ∀ i j, ¬ R i j → M j i = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by intro X Y h k i j e; rw [Matrix.add_apply,h i j e,k i j e,add_zero]
  smul_mem' := by intro r X h i j e; rw [Matrix.smul_apply,h i j e,smul_zero]

def entries (K : Type*) [Field K] (R : Fin d → Fin d → Prop) [DecidableRel R] :
    shape K R ≃ₗ[K] ({ij : Fin d × Fin d // R ij.1 ij.2} → K) where
  toFun X ij := X.val ij.val.2 ij.val.1
  invFun f := ⟨Matrix.of fun j i => if e : R i j then f ⟨(i,j),e⟩ else 0,
    by intro i j e; simp [e]⟩
  left_inv X := by
    apply Subtype.ext
    ext j i
    by_cases e : R i j
    · simp [e]
    · simp [e,X.property i j e]
  right_inv f := by funext ij; simp [ij.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shape_dim (K : Type*) [Field K] (R : Fin d → Fin d → Prop) [DecidableRel R] :
    finrank K (shape K R) = Fintype.card {ij : Fin d × Fin d // R ij.1 ij.2} := by
  rw [(entries K R).finrank_eq,finrank_pi]

theorem support {M : Mat K d} (h : M ∈ alg A) : M ∈ shape K (reach A) := by
  induction h using Algebra.adjoin_induction with
  | mem X h =>
    obtain ⟨i,rfl⟩ := h
    exact fun j k ne => by_contra fun nz => ne (ReflTransGen.single ⟨i,nz⟩)
  | algebraMap r =>
    intro i j ne
    have e : j ≠ i := by rintro rfl; exact ne .refl
    simp [Algebra.algebraMap_eq_smul_one,e]
  | add X Y _ _ h k => exact Submodule.add_mem _ h k
  | mul X Y _ _ h k =>
    intro i j ne
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : reach A i t
    · rw [h t j (fun he => ne (ht.trans he)),zero_mul]
    · rw [k i t ht,mul_zero]

theorem algebra_eq {r : Fin d → K} (hr : Function.Injective r)
    (hc : alt K l A = diagonal r) : (alg A).toSubmodule = shape K (reach A) := by
  refine le_antisymm (fun _ h => support h) ?_
  intro X hx
  rw [matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => ?_
  by_cases h : reach A i j
  · have hm := (alg A).smul_mem (unit_of_reach (projector hr hc) h) (X j i)
    simpa using hm
  rw [hx _ _ h]
  simp

open scoped Classical in
theorem algebra_dim {r : Fin d → K} (hr : Function.Injective r)
    (hc : alt K l A = diagonal r) : finrank K (alg A).toSubmodule =
      Fintype.card {ij : Fin d × Fin d // reach A ij.1 ij.2} := by
  rw [algebra_eq hr hc,shape_dim]

theorem paths_bound (A : Fin l → Mat K d) (m : ℕ) :
    words A m ≤ shape K (path A m) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  induction m with
  | zero =>
    intro i j e
    change i ≠ j at e
    simp [word,Ne.symm e]
  | succ m ih =>
    intro i j e
    dsimp only
    rw [word_cons,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases ht : path A m i k
    · have hz : A (w 0) j k = 0 := by_contra fun nz => e ⟨k,ht,w 0,nz⟩
      rw [Function.comp_apply,hz,zero_mul]
    · have hz : word (fun a : Fin m => (A ∘ w) a.succ) k i = 0 :=
        ih (fun a => w a.succ) i k ht
      rw [hz,mul_zero]

open scoped Classical in
theorem word_paths_dim (A : Fin l → Mat K d) (m : ℕ) :
    finrank K (words A m) ≤ Fintype.card {ij : Fin d × Fin d // path A m ij.1 ij.2} :=
  (Submodule.finrank_mono (paths_bound A m)).trans_eq (shape_dim K _)

theorem no_loop {m : ℕ} (h : ∀ i, ¬ path A m i i) {X : Mat K d}
    (hx : X ∈ words A m) : X.trace = 0 :=
  Finset.sum_eq_zero fun i _ => paths_bound A m hx i i (h i)

def coords (K : Type*) [Field K] (S : Set (Fin d)) : Submodule K (Fin d → K) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro X Y h k i e; rw [Pi.add_apply,h i e,k i e,add_zero]
  smul_mem' := by intro r X h i e; rw [Pi.smul_apply,h i e,smul_zero]

def invariant (A : Fin l → Mat K d) (U : Submodule K (Fin d → K)) :=
  ∀ i, ∀ x ∈ U, A i *ᵥ x ∈ U

def closed (A : Fin l → Mat K d) (S : Set (Fin d)) :=
  ∀ i ∈ S, ∀ j, arrow A i j → j ∈ S

theorem invariant_alg {U : Submodule K (Fin d → K)} (h : invariant A U)
    {M : Mat K d} (hm : M ∈ alg A) : ∀ x ∈ U, M *ᵥ x ∈ U := by
  induction hm using Algebra.adjoin_induction with
  | mem M he => obtain ⟨i,rfl⟩ := he; exact h i
  | algebraMap r =>
    intro x hx
    rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]
    exact U.smul_mem _ hx
  | add X Y _ _ h k => intro x hx; rw [add_mulVec]; exact U.add_mem (h _ hx) (k _ hx)
  | mul X Y _ _ h k => intro x hx; rw [← mulVec_mulVec]; exact h _ (k _ hx)

theorem coords_single (S : Set (Fin d)) (i : Fin d) :
    Pi.single i (1 : K) ∈ coords K S ↔ i ∈ S := by
  constructor
  · intro h
    by_contra ne
    simpa using h i ne
  intro hi j hj
  simp [show j ≠ i from fun e => hj (e.symm ▸ hi)]

theorem coords_iff (S : Set (Fin d)) : invariant A (coords K S) ↔ closed A S := by
  constructor
  · rintro h i hi j ⟨k,hk⟩
    by_contra ne
    have e := h k _ ((coords_single S i).mpr hi) j ne
    apply hk
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using e
  intro h k x hx j hj
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · have hz : A k j i = 0 := by_contra fun ne => hj (h i hi j ⟨k,ne⟩)
    exact mul_eq_zero_of_left hz _
  exact mul_eq_zero_of_right _ (hx i hi)

theorem invariant_iff {r : Fin d → K} (hr : Function.Injective r)
    (hc : alt K l A = diagonal r) (U : Submodule K (Fin d → K)) :
    invariant A U ↔ ∃ S, closed A S ∧ U = coords K S := by
  constructor
  · intro h
    let S := {i | Pi.single i (1 : K) ∈ U}
    have he : U = coords K S := by
      apply le_antisymm
      · intro x hx i hi
        by_contra ne
        apply hi
        have ht := invariant_alg h (projector hr hc i) x hx
        rw [single_mulVec,one_mul] at ht
        change Pi.single i (x i) ∈ U at ht
        change Pi.single i (1 : K) ∈ U
        simpa [← Pi.single_smul,ne] using U.smul_mem (x i)⁻¹ ht
      intro x hx
      have e : x = ∑ i, x i • Pi.single i (1 : K) := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      rw [e]
      apply U.sum_mem
      intro i _
      by_cases hi : i ∈ S
      · exact U.smul_mem _ hi
      · rw [hx i hi,zero_smul]; exact U.zero_mem
    exact ⟨S,(coords_iff S).mp (he ▸ h),he⟩
  rintro ⟨S,hS,rfl⟩
  exact (coords_iff S).mpr hS

theorem irreducible_iff {r : Fin d → K} (hr : Function.Injective r)
    (hc : alt K l A = diagonal r) :
    (∀ U, invariant A U → U = ⊥ ∨ U = ⊤) ↔ ∀ i j, reach A i j := by
  constructor
  · intro h i j
    let S := {k | reach A i k}
    have hs : closed A S := fun _ he _ e => ReflTransGen.tail he e
    rcases h _ ((coords_iff S).mpr hs) with e|e
    · have hi := (coords_single (K := K) S i).mpr ReflTransGen.refl
      rw [e,Submodule.mem_bot] at hi
      have t := congrFun hi i
      simp at t
    exact (coords_single (K := K) S j).mp (by rw [e]; trivial)
  intro h U hu
  obtain ⟨S,hs,rfl⟩ := (invariant_iff hr hc U).mp hu
  by_cases he : S.Nonempty
  · obtain ⟨i,hi⟩ := he
    have hall (j) : j ∈ S := by
      have e := h i j
      induction e with
      | refl => exact hi
      | tail _ e ih => exact hs _ ih _ e
    right
    exact top_unique fun x _ j hj => (hj (hall j)).elim
  left
  exact bot_unique fun x hx => show x = 0 from funext fun i => hx i fun hi => he ⟨i,hi⟩

end GC.Graph
