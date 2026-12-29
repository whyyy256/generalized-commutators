module

public import Commutators.Binary
public import Mathlib.RingTheory.SimpleRing.Matrix

/-! Square-zero generators, full matrix units and a decomposition over the centralizer. -/
@[expose] public noncomputable section
open Matrix
namespace GC
universe u v
variable {R : Type u} [Ring R] {X Y : R}

/-- Normalize the second generator without changing the first. -/
theorem normalize_pair (hx : X*X = 0) (hu : IsUnit (br X Y)) :
    ∃ Z : R, Z*Z = 0 ∧ X*Z + Z*X = 1 := by
  obtain ⟨T,ht,_⟩ := isUnit_iff_exists.mp hu
  have hc : br X Y * X = -(X * br X Y) := by
    rw [br,sub_mul,mul_sub,mul_assoc Y,hx,← mul_assoc X X,hx,zero_mul,mul_zero,
      sub_zero,zero_sub,neg_neg,mul_assoc]
  have hi : X*T = -(T*X) := by
    apply hu.mul_left_cancel
    rw [← mul_assoc,hc,neg_mul,mul_assoc,ht,mul_one,mul_neg,← mul_assoc,ht,one_mul]
  let h := Y*T
  have hf : X*h+h*X = 1 := by
    rw [br,sub_mul,mul_assoc Y,hi,mul_neg,sub_neg_eq_add,mul_assoc,← mul_assoc Y] at ht
    exact ht
  have hx' : X*h*X = X := by
    have he := congrArg (· * X) hf
    simpa only [add_mul,mul_assoc h,hx,mul_zero,add_zero,one_mul] using he
  have hz : X*h*(h*X) = 0 := by
    rw [show h*X = 1-X*h by rw [← hf,add_sub_cancel_left],mul_sub,mul_one,
      ← mul_assoc (X*h) X h,hx',sub_self]
  refine ⟨h*X*h,?_,?_⟩
  · calc
      _ = h*(X*h*(h*X))*h := by simp only [mul_assoc]
      _ = 0 := by rw [hz,mul_zero,zero_mul]
  rw [← mul_assoc X,← mul_assoc X,hx',mul_assoc h X h,mul_assoc h (X*h) X,hx',hf]

structure FullUnits (R : Type u) [Ring R] where
  e : Fin 2 → Fin 2 → R
  mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0
  total : ∑ i, e i i = 1

theorem full_units (hx : X*X = 0) (hu : IsUnit (br X Y)) : Nonempty (FullUnits R) := by
  obtain ⟨Z,hz,h⟩ := normalize_pair hx hu
  have hx' : X*Z*X = X := by
    simpa only [add_mul,mul_assoc Z,hx,mul_zero,add_zero,one_mul] using congrArg (· * X) h
  have hz' : Z*X*Z = Z := by
    simpa only [add_mul,mul_assoc X,hz,mul_zero,zero_add,one_mul] using congrArg (· * Z) h
  refine ⟨⟨!![X*Z,X;Z,Z*X],?_,by simpa [Fin.sum_univ_two] using h⟩⟩
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [← mul_assoc,hx',hz',hx,hz,mul_assoc X Z Z,mul_assoc Z X X]

variable (K : Type v) [Field K] [Algebra K R] (E : FullUnits R)

def coefficients : Subalgebra K R :=
  Subalgebra.centralizer K {x | ∃ i j, x = E.e i j}

private theorem compress (a : R) (i j k l : Fin 2) :
    E.e k l * (∑ t, E.e t i * a * E.e j t) = E.e k i * a * E.e j l := by
  simp [-Fin.sum_univ_two,Finset.mul_sum,← mul_assoc,E.mul,ite_mul]

private theorem compress' (a : R) (i j k l : Fin 2) :
    (∑ t, E.e t i * a * E.e j t) * E.e k l = E.e k i * a * E.e j l := by
  simp [-Fin.sum_univ_two,Finset.sum_mul,mul_assoc,E.mul,mul_ite]

def blocks (a : R) : Matrix (Fin 2) (Fin 2) (coefficients K E) :=
  Matrix.of fun i j => ⟨∑ t, E.e t i * a * E.e j t, by
    rw [coefficients,Subalgebra.mem_centralizer_iff]
    rintro _ ⟨k,l,rfl⟩
    rw [compress,compress']⟩

def assemble (s : Matrix (Fin 2) (Fin 2) (coefficients K E)) : R :=
  ∑ i, ∑ j, ↑(s i j) * E.e i j

theorem assemble_blocks (a : R) : assemble K E (blocks K E a) = a := by
  simp only [assemble,blocks,of_apply,compress',← Finset.mul_sum,← Finset.sum_mul,E.total,
    one_mul,mul_one]

private theorem component (s : Matrix (Fin 2) (Fin 2) (coefficients K E)) (t i j : Fin 2) :
    E.e t i * assemble K E s * E.e j t = ↑(s i j) * E.e t t := by
  have comm (k l : Fin 2) : E.e t i * ↑(s k l) = ↑(s k l) * E.e t i :=
    (Subalgebra.mem_centralizer_iff K).mp (s k l).property _ ⟨t,i,rfl⟩
  simp only [assemble,Finset.mul_sum,← mul_assoc,comm]
  simp [-Fin.sum_univ_two,Finset.sum_mul,mul_assoc,E.mul,apply_ite]

theorem blocks_assemble (s : Matrix (Fin 2) (Fin 2) (coefficients K E)) :
    blocks K E (assemble K E s) = s := by
  ext i j
  simp only [blocks,of_apply,component,← Finset.mul_sum,E.total,mul_one]

/-- The coefficient algebra is the centralizer of the four units. -/
def matrix_decomposition : R ≃ₐ[K] Matrix (Fin 2) (Fin 2) (coefficients K E) where
  toFun := blocks K E
  invFun := assemble K E
  left_inv := assemble_blocks K E
  right_inv := blocks_assemble K E
  map_add' a b := by
    ext i j
    rw [Matrix.add_apply]
    simp only [blocks,of_apply,Subalgebra.coe_add,mul_add,add_mul,Finset.sum_add_distrib]
  map_mul' a b := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [blocks,of_apply, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
    have eq (k t : Fin 2) :
        (∑ l, E.e l i * a * E.e k l) * (E.e t k * b * E.e j t) =
          E.e t i * a * E.e k k * b * E.e j t := by
      rw [← mul_assoc,← mul_assoc,compress']
    simp only [Finset.mul_sum,eq]
    rw [Finset.sum_comm (f:= fun k t => E.e t i * a * E.e k k * b * E.e j t)]
    simp only [← Finset.sum_mul,← Finset.mul_sum,E.total,one_mul,mul_assoc]
  map_smul' r a := by
    ext i j
    rw [Matrix.smul_apply]
    simp only [blocks,of_apply,Subalgebra.coe_smul,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

def HasBlocks (K : Type v) (R : Type u) [Field K] [Ring R] [Algebra K R] : Prop :=
  ∃ (S : Type u) (_ : Ring S) (_ : Algebra K S),
    Nonempty (R ≃ₐ[K] Matrix (Fin 2) (Fin 2) S)

private theorem model (S : Type*) [Ring S] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) S, X*X = 0 ∧ IsUnit (br X Y) := by
  let X : Matrix (Fin 2) (Fin 2) S := !![0,1;0,0]
  let Y : Matrix (Fin 2) (Fin 2) S := !![0,0;1,0]
  have hx : X*X = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hb : br X Y * br X Y = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [br,X,Y]
  have hu : IsUnit (br X Y) := isUnit_iff_exists.mpr ⟨_,hb,hb⟩
  exact ⟨X,Y,hx,hu⟩

theorem square_blocks :
    (∃ X Y : R, X*X = 0 ∧ IsUnit (br X Y)) ↔ HasBlocks K R := by
  constructor
  · rintro ⟨X,Y,h,u⟩
    obtain ⟨F⟩ := full_units h u
    exact ⟨coefficients K F,inferInstance,inferInstance,⟨matrix_decomposition K F⟩⟩
  rintro ⟨S,_,_,⟨f⟩⟩
  obtain ⟨X,Y,hx,hu⟩ := model S
  exact ⟨f.symm X,f.symm Y,by rw [← map_mul,hx,map_zero],by simpa [br] using hu.map f.symm⟩

theorem square_embedding [Nontrivial R] :
    (∃ X Y : R, X*X = 0 ∧ IsUnit (br X Y)) ↔
      ∃ φ : Mat K 2 →ₐ[K] R, Function.Injective φ := by
  constructor
  · intro h
    obtain ⟨S,_,_,⟨f⟩⟩ := (square_blocks K).mp h
    let φ : Mat K 2 →ₐ[K] R := f.symm.toAlgHom.comp (Algebra.ofId K S).mapMatrix
    exact ⟨φ,φ.toRingHom.injective⟩
  rintro ⟨φ,_⟩
  obtain ⟨X,Y,hx,hu⟩ := model K
  exact ⟨φ X,φ Y,by rw [← map_mul,hx,map_zero],by simpa [br] using hu.map φ⟩

end GC
