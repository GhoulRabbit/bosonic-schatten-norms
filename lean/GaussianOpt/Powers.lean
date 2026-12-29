import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace GaussianOpt


/-! Positive powers and their divided differences. The two arguments
of weight are u and v = 1/t, so the comparison also covers u = 1/t. -/

def slope (θ a b : ℝ) : ℝ :=
  if a = b then θ * a ^ (θ - 1) else (a ^ θ - b ^ θ) / (a - b)

def weight (θ u v : ℝ) : ℝ := slope θ u 1 * slope θ v 1 / slope θ u v

def fraction (x : ℝ) : ℝ := x / (1+x)

variable {θ a b : ℝ}

theorem slope_diag (θ x : ℝ) : slope θ x x = θ * x ^ (θ - 1) := ite_eq_left rfl

theorem difference (θ a b : ℝ) :
    slope θ a b * (a - b) = a ^ θ - b ^ θ := by
  by_cases h : a = b
  · subst b; simp
  · rw [slope, ite_eq_right h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem slope_pos (ht : 0 < θ) (ha : 0 < a) (hb : 0 < b) :
    0 < slope θ a b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [slope, ite_eq_right h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_rpow ha.le h ht)) (sub_neg.mpr h)
  · subst b; rw [slope_diag]; positivity
  · rw [slope, ite_eq_right h.ne']
    exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow hb.le h ht)) (sub_pos.mpr h)

theorem weight_pos (ht : 0 < θ) (ha : 0 < a) (hb : 0 < b) :
    0 < weight θ a b :=
  div_pos (mul_pos (slope_pos ht ha one_pos) (slope_pos ht hb one_pos)) (slope_pos ht ha hb)

theorem slope_dual (ht : 0 < θ) (ha : 0 < a) (hb : 0 < b) :
    slope θ⁻¹ (a ^ θ) (b ^ θ) = (slope θ a b)⁻¹ := by
  have hp := Real.rpow_pos_of_pos ha θ
  by_cases h : a = b
  · subst b
    rw [slope_diag, slope_diag, Real.rpow_sub_one hp.ne',
      Real.rpow_rpow_inv ha.le ht.ne', Real.rpow_sub_one ha.ne']
    field_simp
  · have h' := (Real.rpow_left_inj ha.le hb.le ht.ne').not.mpr h
    rw [slope, ite_eq_right h', slope, ite_eq_right h, Real.rpow_rpow_inv ha.le ht.ne',
      Real.rpow_rpow_inv hb.le ht.ne', inv_div]

theorem slope_invert (θ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    slope θ a⁻¹ b⁻¹ = ((a*b)/(a^θ*b^θ)) * slope θ a b := by
  have hpa := Real.rpow_pos_of_pos ha θ
  have hpb := Real.rpow_pos_of_pos hb θ
  by_cases h : a = b
  · subst b
    rw [slope_diag, slope_diag, Real.inv_rpow ha.le, Real.rpow_sub_one ha.ne']
    field_simp
  · have h1 := sub_ne_zero.mpr h
    have h2 : a⁻¹ - b⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne h)
    rw [slope, ite_eq_right (inv_injective.ne h), div_eq_iff h2, slope, ite_eq_right h,
      Real.inv_rpow ha.le, Real.inv_rpow hb.le]
    field_simp
    ring

theorem weight_dual (ht : 0 < θ) (ha : 0 < a) (hb : 0 < b) :
    weight θ⁻¹ (a ^ θ) (b ^ θ) = (weight θ a b)⁻¹ := by
  have hx := slope_dual ht ha one_pos
  have hy := slope_dual ht hb one_pos
  rw [Real.one_rpow] at hx hy
  rw [weight, weight, hx, hy, slope_dual ht ha hb]
  simp only [← mul_inv, div_eq_mul_inv, mul_comm]

theorem weight_invert (ht : 0 < θ) (ha : 0 < a) (hb : 0 < b) :
    weight θ a⁻¹ b⁻¹ = weight θ a b := by
  have hpa := Real.rpow_pos_of_pos ha θ
  have hpb := Real.rpow_pos_of_pos hb θ
  have hd := slope_pos ht ha hb
  have hx := slope_invert θ ha one_pos
  have hy := slope_invert θ hb one_pos
  simp only [inv_one, Real.one_rpow, mul_one] at hx hy
  rw [weight, weight, hx, hy, slope_invert θ ha hb]
  field_simp

theorem fraction_flip {x : ℝ} (h : 0 < x) :
    fraction x + fraction x⁻¹ = 1 := by
  unfold fraction
  have hd : 0 < 1 + x := by positivity
  have hi : 0 < 1 + x⁻¹ := by positivity
  field_simp
  ring

theorem k_complement (ht : 0 < θ) (ha : 0 < a) (hb : 0 < b) :
    fraction (weight θ a b) + fraction (weight θ⁻¹ (a ^ (-θ)) (b ^ (-θ))) = 1 := by
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le,
    weight_invert (inv_pos.mpr ht) (Real.rpow_pos_of_pos ha θ) (Real.rpow_pos_of_pos hb θ),
    weight_dual ht ha hb]
  exact fraction_flip (weight_pos ht ha hb)

end GaussianOpt
