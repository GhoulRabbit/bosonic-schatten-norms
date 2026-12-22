import GaussianOpt.Faces

noncomputable section
namespace GaussianOpt


/-! The two orders of the tilted Hessian and the entry relation between
a ladder commutator and its powered analogue. The proofs allow y = x
and y = z*x without division by either difference. -/

variable {θ x y z : ℝ}

theorem hessian_A (ht : 0 < θ) (hx : 0 < x) (hy : 0 < y) :
    (1 - faceA θ (y/x)) / faceA θ (y/x) = x^θ / y / slope θ x y := by
  have h := div_pos hy hx
  have hp := Real.rpow_pos_of_pos hx θ
  have hd := slope_pos ht h one_pos
  rw [odds_A ht h, slope_scale θ hx hy]
  field_simp
  ring

theorem hessian_B (ht : 0 < θ) (hx : 0 < x) (hy : 0 < y) :
    (1 - faceB θ (y/x)) / faceB θ (y/x) = y^θ / x / slope θ x y := by
  have h := div_pos hy hx
  have hp := Real.rpow_pos_of_pos hx θ
  have hd := slope_pos ht h one_pos
  rw [odds_B ht h, slope_scale θ hx hy, Real.div_rpow hy.le hx.le]
  field_simp

theorem transition (ht : 0 < θ) (hx : 0 < x) (hz : 0 < z) (hlt : z < 1) :
    weight θ x z * ((x^θ - z^θ)/(1 - z^θ)) =
      slope θ x 1 * ((x-z)/(1-z)) := by
  have hd := slope_pos ht hx hz
  have hb := slope_pos ht hz one_pos
  have h1 := sub_ne_zero.mpr hlt.ne'
  have he : 1 - z^θ = slope θ z 1 * (1-z) := by
    have hg := difference θ z 1
    rw [Real.one_rpow] at hg
    linarith only [hg]
  rw [weight, ← difference θ x z, he]
  field_simp
  ring

theorem ladder_entry (ht : 0 < θ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hlt : z < 1) :
    (y^θ - z^θ*x^θ)/(1-z^θ) =
      (slope θ x y / weight θ (y/x) z) * ((y-z*x)/(1-z)) := by
  have h := div_pos hy hx
  have hw := weight_pos ht h hz
  have hp := Real.rpow_pos_of_pos hx θ
  have hr : y^θ - z^θ*x^θ = x^θ * ((y/x)^θ-z^θ) := by
    rw [Real.div_rpow hy.le hx.le, mul_sub, mul_div_cancel₀ _ hp.ne', mul_comm (x^θ)]
  have hs : y - z*x = x * (y/x-z) := by
    rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_comm]
  rw [div_mul_eq_mul_div, eq_div_iff hw.ne', hr, hs, mul_div_assoc, mul_div_assoc,
    slope_scale θ hx hy]
  calc
    _ = x^θ * (weight θ (y/x) z * (((y/x)^θ - z^θ) / (1 - z^θ))) := by ring
    _ = _ := by
      rw [transition ht h hz hlt]
      generalize (y/x - z) / (1-z) = t
      field_simp
      ring

theorem mode_coeff (ht : 0 < θ) (hz : 0 < z) (hlt : z < 1) :
    (1 - faceA θ z⁻¹) / faceA θ z⁻¹ = z^θ*(1-z)/(1-z^θ) ∧
    (1 - faceB θ z⁻¹) / faceB θ z⁻¹ = (1-z)/(z*(1-z^θ)) := by
  have hd : slope θ z 1 = (1-z^θ)/(1-z) := by
    rw [slope, if_neg hlt.ne, Real.one_rpow, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hn := sub_ne_zero.mpr hlt.ne'
  have hp := sub_ne_zero.mpr (Real.rpow_lt_one hz.le hlt ht).ne'
  rw [faceA_invert θ hz, faceB_invert θ hz, odds_A ht hz, odds_B ht hz, hd]
  constructor <;> field_simp

end GaussianOpt
