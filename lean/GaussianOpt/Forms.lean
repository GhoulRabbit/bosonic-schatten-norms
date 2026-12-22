import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped RealInnerProductSpace
namespace GaussianOpt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! Real inner products include the realification of complex Hilbert spaces.
The same four simultaneous bounds will be used on two shifted vectors. -/

def qf (A : H →ₗ[ℝ] H) (x : H) : ℝ := ⟪x, A x⟫

def symmetric (A : H →ₗ[ℝ] H) : Prop := ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫

def positive (A : H →ₗ[ℝ] H) : Prop := ∀ x, 0 ≤ qf A x

theorem qf_sub (A : H →ₗ[ℝ] H) (ha : symmetric A) (x y : H) :
    qf A (x-y) = qf A x - 2 * ⟪x,A y⟫ + qf A y := by
  unfold qf
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ha y x]
  ring

theorem qf_shift_down (A : H →ₗ[ℝ] H) (ha : symmetric A) (x y : H) :
    qf A (x - (2:ℝ) • y) = qf A x - 4 * ⟪y,A x⟫ + 4 * qf A y := by
  rw [qf_sub A ha]
  simp only [qf, map_smul, real_inner_smul_right, real_inner_smul_left, ha x y]
  ring

theorem qf_shift_up (A : H →ₗ[ℝ] H) (ha : symmetric A) (x y : H) :
    qf A (x + (2:ℝ) • y) = qf A x + 4 * ⟪y,A x⟫ + 4 * qf A y := by
  unfold qf
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  simp only [map_smul, real_inner_smul_right, real_inner_smul_left, ha x y]
  ring

structure Pairing (V : Type*) (W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  embed : V →ₗ[ℝ] W
  pull : W →ₗ[ℝ] V
  adjoint : ∀ v w, ⟪embed v,w⟫ = ⟪v,pull w⟫
  left : ∀ v, pull (embed v) = v

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem Pairing.norm_sq (P : Pairing V H) (v : V) : ‖P.embed v‖^2 = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq, P.adjoint, P.left, real_inner_self_eq_norm_sq]

def Pairing.loss (P : Pairing V H) (x : H) : ℝ := ‖x‖^2 - ‖P.pull x‖^2

theorem Pairing.loss_embed (P : Pairing V H) (v : V) : P.loss (P.embed v) = 0 := by
  rw [Pairing.loss, P.left, P.norm_sq, sub_self]

theorem Pairing.loss_sub (P : Pairing V H) (x : H) (v : V) :
    P.loss (x - P.embed v) = P.loss x := by
  unfold Pairing.loss
  rw [map_sub, P.left, norm_sub_sq_real, norm_sub_sq_real, P.norm_sq,
      real_inner_comm (P.embed v) x, P.adjoint, real_inner_comm (P.pull x) v]
  ring

theorem Pairing.loss_add (P : Pairing V H) (x : H) (v : V) :
    P.loss (x + P.embed v) = P.loss x := by
  simpa only [map_neg, sub_neg_eq_add] using P.loss_sub x (-v)

end GaussianOpt
