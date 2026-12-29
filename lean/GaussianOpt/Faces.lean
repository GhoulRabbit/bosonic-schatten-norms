import GaussianOpt.Powers

noncomputable section
namespace GaussianOpt


def faceA (θ u : ℝ) := fraction (u * slope θ u 1)
def faceB (θ u : ℝ) := fraction (slope θ u 1 / u^θ)

variable {θ u x y : ℝ}

theorem fraction_odds {a : ℝ} (ha : 0 < a) :
    (1 - fraction a) / fraction a = 1 / a := by
  unfold fraction
  field_simp
  ring

theorem odds_A (ht : 0 < θ) (hu : 0 < u) :
    (1 - faceA θ u) / faceA θ u = 1 / (u * slope θ u 1) :=
  fraction_odds (mul_pos hu (slope_pos ht hu one_pos))

theorem odds_B (ht : 0 < θ) (hu : 0 < u) :
    (1 - faceB θ u) / faceB θ u = u ^ θ / slope θ u 1 := by
  have h := fraction_odds (div_pos (slope_pos ht hu one_pos) (Real.rpow_pos_of_pos hu θ))
  rw [one_div, inv_div] at h
  exact h

theorem faceA_invert (θ : ℝ) (hu : 0 < u) : faceA θ u⁻¹ = faceB θ u := by
  have he := slope_invert θ hu one_pos
  simp only [inv_one, Real.one_rpow, mul_one] at he
  rw [faceA, faceB, he]
  congr 1
  field_simp

theorem faceB_invert (θ : ℝ) (hu : 0 < u) : faceB θ u⁻¹ = faceA θ u := by
  rw [← faceA_invert θ (inv_pos.mpr hu), inv_inv]

theorem faceA_complement (ht : 0 < θ) (hu : 0 < u) :
    faceA θ u + faceA θ⁻¹ (u ^ (-θ)) = 1 := by
  have he := slope_dual ht hu one_pos
  rw [Real.one_rpow] at he
  rw [Real.rpow_neg hu.le, faceA_invert _ (Real.rpow_pos_of_pos hu θ), faceB, he,
    Real.rpow_rpow_inv hu.le ht.ne', div_eq_mul_inv, ← mul_inv, mul_comm, faceA]
  exact fraction_flip (mul_pos hu (slope_pos ht hu one_pos))

theorem faceB_complement (ht : 0 < θ) (hu : 0 < u) :
    faceB θ u + faceB θ⁻¹ (u ^ (-θ)) = 1 := by
  rw [← faceA_invert θ hu, ← faceA_invert _ (Real.rpow_pos_of_pos hu _),
    ← Real.inv_rpow hu.le]
  exact faceA_complement ht (inv_pos.mpr hu)

theorem face_formula (ht : 0 < θ) (hu : 0 < u) (hne : u ≠ 1) :
    faceB θ u = (u ^ θ - 1) / (u ^ (1+θ) - 1) ∧ faceA θ u = u * faceB θ u := by
  have hd := slope_pos ht hu one_pos
  have hpp := Real.rpow_pos_of_pos hu θ
  have eq := difference θ u 1
  rw [Real.one_rpow] at eq
  have es : 1 + u * slope θ u 1 = slope θ u 1 + u ^ θ := by linarith only [eq]
  have ha : 0 < slope θ u 1 + u ^ θ := by positivity
  have hb : faceB θ u = slope θ u 1 / (slope θ u 1 + u ^ θ) := by
    have haux : 1 + slope θ u 1 / u^θ = (slope θ u 1 + u^θ) / u^θ := by
      rw [add_div, div_self hpp.ne', add_comm]
    rw [faceB, fraction, haux, div_div_div_cancel_right₀ hpp.ne']
  have h1 : u ^ (1+θ) - 1 = (slope θ u 1 + u ^ θ) * (u-1) := by
    rw [Real.rpow_add hu, Real.rpow_one]; linarith only [eq]
  rw [hb, faceA, fraction, es, h1, ← eq]
  constructor
  · rw [mul_div_mul_right _ _ (sub_ne_zero.mpr hne)]
  · rw [mul_div_assoc]

theorem face_one (θ : ℝ) : faceA θ 1 = θ / (1+θ) ∧ faceB θ 1 = θ / (1+θ) := by
  simp only [faceA, faceB, slope_diag, Real.one_rpow, mul_one, one_mul, div_one,
    fraction, and_self]

theorem slope_symm (θ x y : ℝ) : slope θ x y = slope θ y x := by
  by_cases h : x = y
  · rw [h]
  · rw [slope, ite_eq_right h, slope, ite_eq_right (Ne.symm h), ← neg_div_neg_eq, neg_sub, neg_sub]

theorem slope_scale (θ : ℝ) (hx : 0 < x) (hy : 0 < y) :
    slope θ x y = x^θ / x * slope θ (y/x) 1 := by
  have hne := hx.ne'
  by_cases h : x = y
  · subst y
    rw [slope_diag, div_self hne, slope_diag, Real.one_rpow, Real.rpow_sub_one hne]; ring
  · have eq := difference θ (y/x) 1
    rw [Real.div_rpow hy.le hx.le, Real.one_rpow] at eq
    rw [slope_symm, slope, ite_eq_right (Ne.symm h), div_eq_iff (sub_ne_zero.mpr (Ne.symm h))]
    calc
      _ = x^θ * (y^θ / x^θ - 1) := by
        have hp := Real.rpow_pos_of_pos hx θ
        field_simp
      _ = _ := by rw [← eq]; field_simp

end GaussianOpt
