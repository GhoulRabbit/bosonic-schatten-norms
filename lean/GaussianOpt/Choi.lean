import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

noncomputable section
open Matrix
open scoped Kronecker
namespace GaussianOpt

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

abbrev Square (I : Type*) := Matrix I I ℂ
abbrev Channel (I J : Type*) := Square I →ₗ[ℂ] Square J

def unitMat (i j : I) : Square I :=
  Matrix.of (fun a b => if i = a ∧ j = b then 1 else 0)

theorem expand_units (A : Square I) :
    ∑ i, ∑ j, A i j • unitMat i j = A := by
  ext a b
  simp [Matrix.sum_apply, unitMat, ite_and]

theorem tr_unit (i j : I) (A : Square I) :
    trace (unitMat i j * A) = A j i := by
  simp [trace, diag, Matrix.mul_apply, unitMat, ite_and]

def choi (P : Channel I J) (w : I → ℂ) : Square (I × J) :=
  ∑ i, ∑ j, (w i * w j) • (unitMat i j ⊗ₖ P (unitMat i j))

omit [Fintype J] in
theorem choi_coeff (P : Channel I J) (w : I → ℂ) (i j : I) (a b : J) :
    choi P w (i,a) (j,b) = (w i*w j) * P (unitMat i j) a b := by
  simp only [choi, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
  simp [unitMat, ite_and]

theorem regularized (P : Channel I J) (w : I → ℂ) (A : Square I) (B : Square J) :
    trace (choi P w * (Aᵀ ⊗ₖ B)) =
      trace (P (diagonal w * A * diagonal w) * B) := by
  conv_rhs => rw [← expand_units (diagonal w * A * diagonal w)]
  simp only [choi, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
    tr_unit, Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable [DecidableEq J]

def adjointChoi (adjP : Channel J I) : Square (I × J) :=
  ∑ a, ∑ b, adjP (unitMat a b) ⊗ₖ unitMat a b

omit [DecidableEq I] in
theorem dual_pairing (P : Channel I J) (adjP : Channel J I)
    (ha : ∀ X Y, trace (adjP Y * X) = trace (Y * P X)) (A : Square I) (F : Square J) :
    trace (adjointChoi adjP * (A ⊗ₖ Fᵀ)) = trace (F * P A) := by
  conv_rhs => rw [← expand_units F]
  simp only [adjointChoi, Finset.sum_mul, smul_mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, tr_unit, ha,
    Matrix.transpose_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L]

/-- Permutation putting the two inputs first. -/
def grouped (C : Square (I × J)) (D : Square (K × L)) :
    Square ((I × K) × (J × L)) :=
  Matrix.of (fun x y => C (x.1.1,x.2.1) (y.1.1,y.2.1) *
    D (x.1.2,x.2.2) (y.1.2,y.2.2))

def productMap (P : Channel I J) (R : Channel K L) : Channel (I × K) (J × L) where
  toFun A := ∑ a, ∑ b, A a b • (P (unitMat a.1 b.1) ⊗ₖ R (unitMat a.2 b.2))
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t A := by simp only [Matrix.smul_apply, smul_eq_mul, MulAction.mul_smul, Finset.smul_sum,
    RingHom.id_apply]

omit [Fintype J] [Fintype L] [DecidableEq J] in
theorem product_unit (P : Channel I J) (R : Channel K L) (a b : I × K) :
    productMap P R (unitMat a b) = P (unitMat a.1 b.1) ⊗ₖ R (unitMat a.2 b.2) := by
  simp [productMap, unitMat, ite_and]

omit [Fintype J] [Fintype L] [DecidableEq J] in
theorem group_choi (P : Channel I J) (R : Channel K L) (w : I → ℂ) :
    choi (productMap P R) (fun i => w i.1) =
      grouped (choi P w) (choi R (fun _ => 1)) := by
  ext ⟨⟨i,k⟩,⟨a,c⟩⟩ ⟨⟨j,l⟩,⟨b,d⟩⟩
  simp only [choi_coeff, product_unit, grouped, Matrix.of_apply, kronecker_apply]
  ring

omit [DecidableEq J] in
theorem joint_pairing (P : Channel I J) (R : Channel K L) (w : I → ℂ)
    (A : Square (I × K)) (B : Square (J × L)) :
    trace (grouped (choi P w) (choi R (fun _ => 1)) * (Aᵀ ⊗ₖ B)) =
      trace (productMap P R (diagonal (fun i => w i.1) * A * diagonal (fun i => w i.1)) * B) := by
  rw [← group_choi, regularized]

end GaussianOpt
