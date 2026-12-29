module

public import Commutators.Windows
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Point sequences over an arbitrary field. The equations and the
independence condition are separate tests on a prospective successor. -/
@[expose] public noncomputable section
open Module
namespace GC
variable {K : Type*} [Field K] {l m s : ℕ}

theorem successor_iff (M : (Fin l → K) →ₗ[K] (Fin s → K)) (H : (Fin l → K) →ₗ[K] K)
    (hH : ∃ v, H v = 1) :
    (∃ v, M v = 0 ∧ H v = 1) ↔
      finrank K (M.domRestrict H.ker).range = finrank K M.range := by
  have le : (M.domRestrict H.ker).range ≤ M.range := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w,rfl⟩
  constructor
  · rintro ⟨v,hv,ev⟩
    suffices (M.domRestrict H.ker).range = M.range by rw [this]
    apply le_antisymm le
    rintro _ ⟨w,rfl⟩
    refine ⟨⟨w-H w • v,LinearMap.mem_ker.mpr (by simp [ev])⟩,?_⟩
    change M (w-H w • v) = M w
    simp [hv]
  intro eq
  obtain ⟨v,hv⟩ := hH
  have mem : M v ∈ (M.domRestrict H.ker).range := by
    rw [Submodule.eq_of_le_of_finrank_le le eq.ge]
    exact ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := mem
  change M w = M v at hw
  exact ⟨v-w,by rw [map_sub,hw,sub_self],
    by rw [map_sub,hv,LinearMap.mem_ker.mp w.property,sub_zero]⟩

theorem successor_dimension (M : (Fin l → K) →ₗ[K] (Fin s → K))
    (H : (Fin l → K) →ₗ[K] K) {v : Fin l → K} (hm : M v = 0) (hv : H v = 1) :
    finrank K (H.domRestrict M.ker).ker + 1 + finrank K M.range = l := by
  have full : (H.domRestrict M.ker).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨⟨x • v,LinearMap.mem_ker.mpr (by simp [hm])⟩,?_⟩
    change H (x • v) = x
    simp [hv]
  have t := (H.domRestrict M.ker).finrank_range_add_finrank_ker
  rw [full,finrank_top,finrank_self] at t
  have r := M.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at r
  omega

/-- The newest input acts on the left. -/
def contraction (c : Fin s → (Fin (m+1) → Fin l) → K) (u : Fin m → Fin l → K) :
    (Fin l → K) →ₗ[K] (Fin s → K) where
  toFun x a := ∑ w, c a w * (x (w 0) * ∏ j : Fin m, u j (w j.succ))
  map_add' x y := by ext; simp [add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    ext; simp [Finset.mul_sum,mul_left_comm,mul_assoc]

theorem equation_successor (c : Fin s → (Fin (m+1) → Fin l) → K)
    (u : Fin m → Fin l → K) (hs : s < l) : ∃ x, x ≠ 0 ∧ contraction c u x = 0 := by
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=contraction c u) (by simpa using hs))
  exact ⟨x,hn,LinearMap.mem_ker.mp hx⟩

/-- Any nonzero initial segment of length m extends indefinitely for
equations of degree m+1. No independence or periodicity is imposed here. -/
theorem infinite_points (c : Fin s → (Fin (m+1) → Fin l) → K)
    (u : Fin m → Fin l → K) (hu : ∀ j, u j ≠ 0) (hs : s < l) :
    ∃ v : ℕ → Fin l → K, (∀ j : Fin m, v j.val = u j) ∧ (∀ n, v n ≠ 0) ∧
      ∀ (a : Fin s) (n : ℕ), ∑ w, c a w * ∏ j, v (n+j.rev.val) (w j) = 0 := by
  choose next hn he using fun z => equation_successor c z hs
  let step (n : ℕ) (p : (k : ℕ) → k < n → Fin l → K) :=
    if h : n < m then u ⟨n,h⟩ else
      next (fun j => p (n-m+j.rev.val) (by have := j.rev.isLt; omega))
  let v := fun n => Nat.strongRecOn (motive:=fun _ => Fin l → K) n step
  have recu (n : ℕ) : v n = if h : n < m then u ⟨n,h⟩ else
      next (fun j => v (n-m+j.rev.val)) := Nat.strongRecOn_eq step n
  refine ⟨v,fun j => by rw [recu,dite_eq_left j.isLt],?_,?_⟩
  · intro n
    rw [recu]
    split
    · exact hu _
    · exact hn _
  intro a n
  have eq := congrFun (he (fun j => v (n+j.rev.val))) a
  have last : v (n+m) = next (fun j => v (n+j.rev.val)) := by
    rw [recu,dite_eq_right (by omega),Nat.add_sub_cancel]
  simp only [Fin.prod_univ_succ,Fin.rev_zero,Fin.val_last,Fin.rev_succ,Fin.val_castSucc,last]
  exact eq

def pointEval (v : Fin m → Fin l → K) :
    ((Fin m → Fin l) → K) →ₗ[K] K where
  toFun c := ∑ w, c w * ∏ j, v j (w j)
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' r x := by simp [mul_assoc,Finset.mul_sum]

theorem rotate_eval (v : Fin m → Fin l → K) (r : Equiv.Perm (Fin m))
    (c : (Fin m → Fin l) → K) :
    pointEval (v ∘ r.symm) c = pointEval v (fun w => c (w ∘ r.symm)) := by
  let E : (Fin m → Fin l) ≃ (Fin m → Fin l) :=
    ⟨(· ∘ r),(· ∘ r.symm),by intro w; ext; simp,by intro w; ext; simp⟩
  change (∑ w, c w * ∏ j, v (r.symm j) (w j)) = ∑ w, c (w ∘ r.symm) * ∏ j, v j (w j)
  apply Fintype.sum_equiv E
  intro w
  have ee : E w ∘ r.symm = w := by ext; simp [E]
  rw [ee,← Equiv.prod_comp r (fun j => v (r.symm j) (w j))]
  simp [E]

/-- Rotation puts the discarded vector back in the kernel. A one-dimensional
equation kernel therefore forces projective return after m+1 steps. -/
theorem unique_return (c : Fin s → (Fin (m+1) → Fin l) → K)
    (rot : ∀ a, (fun w => c a (w ∘ (finRotate (m+1)).symm)) ∈
      Submodule.span K (Set.range c))
    (v : Fin (m+1) → Fin l → K) (hv : v (Fin.last m) ≠ 0)
    (sol : ∀ a, pointEval v (c a) = 0)
    (dim : finrank K (contraction c (fun j => v j.castSucc)).ker = 1)
    {x : Fin l → K} (hx : contraction c (fun j => v j.castSucc) x = 0) :
    ∃ t : K, t • v (Fin.last m) = x := by
  let M := contraction c (fun j => v j.castSucc)
  have inc : Submodule.span K (Set.range c) ≤ (pointEval v).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (sol a)
  have old : M (v (Fin.last m)) = 0 := by
    funext a
    have e := LinearMap.mem_ker.mp (inc (rot a))
    rw [← rotate_eval] at e
    have e0 : (finRotate (m+1)).symm 0 = Fin.last m :=
      (finRotate (m+1)).symm_apply_eq.mpr finRotate_last.symm
    have es (j : Fin m) : (finRotate (m+1)).symm j.succ = j.castSucc :=
      (finRotate (m+1)).symm_apply_eq.mpr (finRotate_of_lt j.isLt).symm
    simp only [pointEval,LinearMap.coe_mk,AddHom.coe_mk,Fin.prod_univ_succ,
      Function.comp_apply,e0,es] at e
    exact e
  let y : M.ker := ⟨_,LinearMap.mem_ker.mpr old⟩
  have ny : y ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have mem : (⟨x,LinearMap.mem_ker.mpr hx⟩ : M.ker) ∈ Submodule.span K {y} := by
    rw [(finrank_eq_one_iff_of_ne_zero y ny).mp dim]
    exact Submodule.mem_top
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
  exact ⟨t,congrArg Subtype.val ht⟩

theorem return_bound (v : ℕ → Fin l → K)
    (ind : LinearIndependent K (fun j : Fin l => v j.val))
    {r : ℕ} (hr : 0 < r) {t : K} (e : t • v 0 = v r) : l ≤ r := by
  by_contra! h
  let i : Fin l := ⟨r,h⟩
  let j : Fin l := ⟨0,by omega⟩
  apply ind.notMem_span i
  change v r ∈ _
  rw [← e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,by simp [i,j]; omega,rfl⟩)

theorem cyclic_period (c : Fin s → (Fin (m+1) → Fin l) → K)
    (rot : ∀ a, (fun w => c a (w ∘ (finRotate (m+1)).symm)) ∈
      Submodule.span K (Set.range c))
    (v : ℕ → Fin l → K) (hv : ∀ n, v n ≠ 0)
    (sol : ∀ (a : Fin s) (n : ℕ), ∑ w, c a w * ∏ j, v (n+j.rev.val) (w j) = 0)
    (dim : ∀ n, finrank K (contraction c (fun j => v (n+1+j.rev.val))).ker = 1) :
    ∀ n, ∃ t : K, t ≠ 0 ∧ t • v n = v (n+(m+1)) := by
  intro n
  let u : Fin (m+1) → Fin l → K := fun j => v (n+j.rev.val)
  have head : u (Fin.last m) = v n := by simp [u]
  have tail : (fun j : Fin m => u j.castSucc) = fun j => v (n+1+j.rev.val) := by
    funext j
    simp only [u,Fin.rev_castSucc,Fin.val_succ]
    congr 1
    omega
  have hx : contraction c (fun j => u j.castSucc) (v (n+(m+1))) = 0 := by
    rw [tail]
    funext a
    have eq := sol a (n+1)
    simp only [Fin.prod_univ_succ,Fin.rev_zero,Fin.val_last,Fin.rev_succ,Fin.val_castSucc,
      show n+1+m = n+(m+1) by omega] at eq
    exact eq
  obtain ⟨t,ht⟩ := unique_return c rot u (by rw [head]; exact hv n) (fun a => sol a n)
    (by rw [tail]; exact dim n) hx
  rw [head] at ht
  exact ⟨t,fun e => hv _ (ht.symm.trans (by rw [e,zero_smul])),ht⟩

end GC
