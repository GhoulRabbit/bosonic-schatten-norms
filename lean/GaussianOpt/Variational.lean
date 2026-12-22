import GaussianOpt.Forms

noncomputable section
open scoped RealInnerProductSpace
namespace GaussianOpt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! The two shifted quadratic forms in the reciprocal-secant comparison.
The standing hypotheses are operator equalities. The minimization and
the use of the same trial vector across all four coordinates are proved. -/

inductive Face
  | A | B | M | N
open Face

structure Spectrum (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  w : Face → (V →ₗ[ℝ] V)
  R : V →ₗ[ℝ] V
  k : V →ₗ[ℝ] V

namespace Spectrum

def f (S : Spectrum H) := S.w A + S.w N
def g (S : Spectrum H) := S.w B + S.w M
def s (S : Spectrum H) := (2:ℝ) • (S.f + S.g) + S.R

def trial (S : Spectrum H) (x z : H) : ℝ :=
  qf S.f (x - (2:ℝ) • z) + qf S.g (x + (2:ℝ) • z) + 2 * qf S.R z

def stationary (S : Spectrum H) (opt : H → H) : Prop :=
  (∀ x, S.s (opt x) = S.f x - S.g x) ∧
  ∀ x, 4 * qf S.k x = qf S.f x + qf S.g x - 2 * qf S.s (opt x)

def realizes (S : Spectrum H) : Prop :=
  ∀ x, (∀ z, 4 * qf S.k x ≤ S.trial x z) ∧ ∃ z, 4 * qf S.k x = S.trial x z

theorem trial_split (S : Spectrum H) (hf : symmetric S.f) (hg : symmetric S.g)
    (hs : symmetric S.s) {opt : H → H} (ho : S.stationary opt) (x z : H) :
    S.trial x z = 4 * qf S.k x + 2 * qf S.s (z - opt x) := by
  rw [trial, qf_shift_down S.f hf, qf_shift_up S.g hg, ho.2 x,
      qf_sub S.s hs, ho.1 x, inner_sub_right]
  have hh : qf S.s z = 2 * (qf S.f z + qf S.g z) + qf S.R z := by
    simp only [qf, s, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, real_inner_smul_right]
  rw [hh]
  ring

theorem of_stationary (S : Spectrum H) (hf : symmetric S.f) (hg : symmetric S.g)
    (hs : symmetric S.s) (hp : positive S.s)
    {opt : H → H} (ho : S.stationary opt) : S.realizes := by
  intro x
  constructor
  · intro z
    rw [S.trial_split hf hg hs ho x z]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (hp _))
  · refine ⟨opt x, ?_⟩
    rw [S.trial_split hf hg hs ho x, sub_self]
    simp only [qf, inner_zero_left, mul_zero, add_zero]

end Spectrum
end GaussianOpt
