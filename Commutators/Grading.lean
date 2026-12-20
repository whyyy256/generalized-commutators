module

public import Commutators.Lengths

/-! A homogeneous tuple shifts the grading of the underlying vector space.
An invertible alternating value forces equality of the sizes of the shifted blocks. -/
@[expose] public noncomputable section
open Matrix Module
namespace GC

variable {K G : Type*} [Field K] [AddCommGroup G] {d l m : ℕ}
variable (g : Fin d → G) (a : G)

/-- Degree a means the block from grade t to grade t+a may be nonzero. -/
def block (K : Type*) [Field K] : Submodule K (Mat K d) where
  carrier := { X | ∀ i j, g i ≠ g j + a → X i j = 0 }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro X Y h k i j e
    rw [Matrix.add_apply,h i j e,k i j e,add_zero]
  smul_mem' := by
    intro r X h i j e
    rw [Matrix.smul_apply,h i j e,smul_zero]

theorem block_mul {b : G} {X Y : Mat K d} (hx : X ∈ block g a K)
    (hy : Y ∈ block g b K) : X*Y ∈ block g (a+b) K := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : g k = g j + b
  · have ne : g i ≠ g k + a := by rw [e,add_assoc,add_comm b]; exact h
    rw [hx i k ne,zero_mul]
  · rw [hy k j e,mul_zero]

theorem block_trace (ha : a ≠ 0) {X : Mat K d} (hx : X ∈ block g a K) :
    X.trace = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact hx i i (by simpa using ha)

theorem words_block {A : Fin l → Mat K d} (h : ∀ i, A i ∈ block g a K) (m : ℕ) :
    words A m ≤ block g (m • a) K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  induction m with
  | zero =>
    intro i j e
    simp only [zero_smul,add_zero] at e
    simp [word,show i ≠ j from fun r => e (congrArg g r)]
  | succ m ih =>
    dsimp only
    rw [word_cons,succ_nsmul,add_comm]
    exact block_mul g a (h (w 0)) (ih (fun i => w i.succ))

variable [DecidableEq G]

def sizeAt (t : G) := (Finset.univ.filter fun i => g i = t).card

theorem size_shift {A : Fin l → Mat K d} (h : ∀ i, A i ∈ block g a K)
    (u : IsUnit (alt K l A)) (t : G) : sizeAt g (t+l • a) = sizeAt g t := by
  have hb := words_block g a h l (alt_mem A)
  have hd := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp u)
  rw [det_apply] at hd
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hp : ∏ i, (alt K l A) (σ i) i ≠ 0 := fun e => hs (by rw [e,smul_zero])
  have hg (i) : g (σ i) = g i + l • a :=
    by_contra fun e => Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _) (hb _ _ e)
  unfold sizeAt
  rw [Finset.card_filter,Finset.card_filter,← Equiv.sum_comp σ]
  simp [hg]

/-- Independent coordinates within a homogeneous block. -/
def blockEquiv (K : Type*) [Field K] :
    block g a K ≃ₗ[K] ({ij : Fin d × Fin d // g ij.1 = g ij.2 + a} → K) where
  toFun X ij := X.val ij.val.1 ij.val.2
  invFun f := ⟨Matrix.of fun i j => if e : g i = g j + a then f ⟨(i,j),e⟩ else 0,
    by intro i j e; simp [e]⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    by_cases e : g i = g j + a
    · simp [e]
    · simp [e,X.property i j e]
  right_inv f := by
    funext ij
    simp [ij.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem block_dim (K : Type*) [Field K] :
    finrank K (block g a K) = ∑ j, sizeAt g (g j + a) := by
  rw [(blockEquiv g a K).finrank_eq,finrank_pi,Fintype.card_subtype,Finset.card_filter,
    Fintype.sum_prod_type,Finset.sum_comm]
  simp only [sizeAt,Finset.card_filter]

theorem block_size (K : Type*) [Field K] [Fintype G] :
    finrank K (block g a K) = ∑ t, sizeAt g t * sizeAt g (t + a) := by
  rw [block_dim,← Finset.sum_fiberwise Finset.univ g]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => g i = t), sizeAt g (t+a) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]; rfl

theorem words_dim_le [Fintype G] {A : Fin l → Mat K d}
    (h : ∀ i, A i ∈ block g a K) (m : ℕ) :
    finrank K (words A m) ≤ ∑ t, sizeAt g t * sizeAt g (t + m • a) := by
  rw [← block_size _ _ K]
  exact Submodule.finrank_mono (words_block g a h m)

/-- Projection onto the entries of a given degree. -/
def project : Mat K d →ₗ[K] Mat K d where
  toFun X := Matrix.of fun i j => if g i = g j + a then X i j else 0
  map_add' X Y := by ext i j; simp; split <;> simp
  map_smul' c X := by ext i j; simp

theorem project_mem (X : Mat K d) : project g a X ∈ block g a K := by
  intro i j ne
  simp [project,ne]

theorem project_eq {X : Mat K d} (h : X ∈ block g a K) : project g a X = X := by
  ext i j
  by_cases e : g i = g j + a
  · simp [project,e]
  · simp [project,e,h i j e]

theorem project_mul (b : G) {X : Mat K d} (h : X ∈ block g a K) (Y : Mat K d) :
    project g (a+b) (X*Y) = X * project g b Y := by
  ext i j
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.mul_apply]
  by_cases e : g i = g j + (a+b)
  · simp only [e,↓reduceIte]
    apply Finset.sum_congr rfl
    intro k _
    split
    · rfl
    next ne =>
      have t : g i ≠ g k + a := by
        intro hk
        rw [hk,add_comm a,← add_assoc] at e
        exact ne (add_right_cancel e)
      rw [h i k t,zero_mul,zero_mul]
  · simp only [e,↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro k _
    split
    next hk =>
      rw [h i k (by rw [hk,add_assoc,add_comm b]; exact e),zero_mul]
    · rw [mul_zero]

/-- Once words of one length span the allowed blocks, every following
length does too. Project the left cofactor expansion of C times C⁻¹ X. -/
theorem full_succ {A : Fin (l+1) → Mat K d} (h : ∀ i, A i ∈ block g a K)
    (u : IsUnit (alt K (l+1) A)) (full : words A m = block g (m • a) K) :
    words A (m+1) = block g ((m+1) • a) K := by
  refine le_antisymm (words_block g a h _) ?_
  rw [succ_nsmul,add_comm]
  intro X hx
  let C := alt K (l+1) A
  have e : X = C * (C⁻¹ * X) := by
    rw [← mul_assoc,mul_nonsing_inv C ((isUnit_iff_isUnit_det _).mp u),one_mul]
  have he : X = ∑ i, A i * project g (m • a) (cof K A i * (C⁻¹ * X)) := by
    calc
      X = project g (a + m • a) (alt K (l+1) A * (C⁻¹ * X)) := by
        rw [← e,project_eq _ _ hx]
      _ = _ := by
        rw [left_expansion,Finset.sum_mul,map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,project_mul _ _ _ (h i)]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  apply prepend
  rw [full]
  exact project_mem _ _ _

theorem full_after {A : Fin (l+1) → Mat K d} (h : ∀ i, A i ∈ block g a K)
    (u : IsUnit (alt K (l+1) A)) (full : words A m = block g (m • a) K)
    {t : ℕ} (ht : m ≤ t) : words A t = block g (t • a) K := by
  induction t, ht using Nat.le_induction with
  | base => exact full
  | succ _ _ ih => exact full_succ g a h u ih

theorem graded_cutoff [Fintype G] [NeZero d] {A : Fin l → Mat K d}
    (h : ∀ i, A i ∈ block g a K) (u : IsUnit (alt K l A))
    (hm : l*((∑ t, sizeAt g t ^ 2)-1) ≤ m) : Stable A m := by
  refine cutoff A u _ (fun k => (words_dim_le g a h _).trans ?_) hm
  have e (t : G) (j : ℕ) : sizeAt g (t + (l*j) • a) = sizeAt g t := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,add_nsmul,← add_assoc,size_shift g a h u,ih]
  simp only [e,pow_two,le_refl]

end GC
