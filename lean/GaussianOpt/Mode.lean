import GaussianOpt.Entries
import Mathlib.Tactic.Module

noncomputable section
namespace GaussianOpt

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! The functions r and ell take values in a real vector space.
In the trace identities this can be the complex numbers. -/

theorem eliminate (S G Z : V →ₗ[ℝ] V)
    (hinj : Function.Injective (fun v => v - S (Z v)))
    (hg : ∀ v, G v - S (Z (G v)) = S v)
    {r ell : V} (h : r = S ell) :
    r = G (ell - Z r) := by
  apply hinj
  change r - S (Z r) = G (ell - Z r) - S (Z (G (ell - Z r)))
  rw [hg, map_sub, h]

theorem first_vanish (S : V →ₗ[ℝ] V)
    (hinj : Function.Injective (fun v => v - S v))
    {r ell : V} (h : r = S ell) (he : r = ell) : ell = 0 ∧ r = 0 := by
  have hz : ell = 0 := by
    apply hinj
    simp only [← h, he, sub_self, map_zero]
  exact ⟨hz, he.trans hz⟩

theorem cancel_self {z d : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hd' : d < 1)
    {r ell c : V} (hr : r = (d / (1-z*d)) • (ell - z • r) + c) :
    r - d • ell = (1-z*d) • c := by
  have h : 1-z*d ≠ 0 := (sub_pos.mpr ((mul_lt_of_lt_one_right hz hd').trans hz')).ne'
  have he := congrArg (fun t : V => (1-z*d) • t) hr
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ h] at he
  calc
    _ = (1-z*d) • r - d • (ell - z • r) := by module
    _ = _ := by rw [he, add_sub_cancel_left]

def normal (z d : ℝ) := (1-d)/(1-z*d)
def scale (z d : ℝ) := Real.sqrt (normal z d*(1-z))
def modeWeight (z d : ℝ) := normal z d/(1-z)

theorem square_weight {z d : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hd' : d < 1) :
    0 < normal z d ∧ 0 < scale z d ∧
    1 / (1-z) - d / (1-z*d) = modeWeight z d ∧
    (Real.sqrt (modeWeight z d))⁻¹ * scale z d = 1-z ∧
    scale z d / normal z d = (Real.sqrt (modeWeight z d))⁻¹ := by
  have hf := sub_pos.mpr hz'
  have hg := sub_pos.mpr ((mul_lt_of_lt_one_right hz hd').trans hz')
  have hb : 0 < normal z d := div_pos (sub_pos.mpr hd') hg
  have hs : 0 < scale z d := Real.sqrt_pos.mpr (mul_pos hb hf)
  refine ⟨hb, hs, ?_, ?_, ?_⟩
  · unfold modeWeight normal
    field_simp
    ring
  · unfold modeWeight scale
    rw [Real.sqrt_div hb.le, Real.sqrt_mul hb.le, inv_div]
    have hr := Real.sqrt_pos.mpr hb
    field_simp
    nlinarith [Real.sq_sqrt hf.le]
  · unfold modeWeight scale
    rw [Real.sqrt_div hb.le, Real.sqrt_mul hb.le, inv_div]
    have hr := Real.sqrt_pos.mpr hb
    field_simp
    rw [mul_comm (Real.sqrt (normal z d)) _, mul_assoc, ← pow_two, Real.sq_sqrt hb.le]

theorem mode_row {ι : Type*} [Fintype ι] {z d : ℝ}
    (hz : 0 < z) (hz' : z < 1) (hd' : d < 1)
    (t w : ι → ℝ) (ht : ∀ j, 0 < t j) (ht' : ∀ j, t j < 1) (hw : ∀ j, w j < 1)
    (C : ι → V →ₗ[ℝ] V) (P : ι → V) (r ell : V)
    (hr : r = (d/(1-z*d)) • (ell-z • r) + ∑ j, C j ((1-t j) • P j)) :
    scale z d • ((1-d)⁻¹ • (r-d • ell)) =
      ∑ j, (Real.sqrt (modeWeight z d))⁻¹ •
        C j ((Real.sqrt (modeWeight (t j) (w j)))⁻¹ • (scale (t j) (w j) • P j)) := by
  have hi := (square_weight hz hz' hd').2.2.2.2
  have hsc : scale z d * ((1-d)⁻¹ * (1-z*d)) = (Real.sqrt (modeWeight z d))⁻¹ := by
    rw [← hi, normal, div_eq_mul_inv, inv_div]
    ring
  rw [cancel_self hz hz' hd' hr, smul_smul (1-d)⁻¹, smul_smul, hsc, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_smul, (square_weight (ht j) (ht' j) (hw j)).2.2.2.1]

end GaussianOpt
