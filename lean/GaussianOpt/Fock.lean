import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace GaussianOpt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! The values Y n m are whole auxiliary blocks. No dimension or
commutation assumption is imposed on them. -/

def raise (i : ι) (n : ι → ℕ) : ι → ℕ := fun j => n j + if j = i then 1 else 0
def lower (i : ι) (n : ι → ℕ) : ι → ℕ := fun j => n j - if j = i then 1 else 0
def thermal (z : ι → ℝ) (n : ι → ℕ) : ℝ := ∏ j, (z j)^(n j)

omit [Fintype ι] in
theorem raise_inj (i : ι) : Function.Injective (raise i) := by
  intro n m he
  funext j
  exact Nat.add_right_cancel (congrFun he j)

omit [Fintype ι] in
theorem raise_lower (i : ι) (n : ι → ℕ) (h : n i ≠ 0) : raise i (lower i n) = n := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [raise, lower, ite_true]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
  · simp [raise, lower, hj]

theorem weight_raise (i : ι) (n : ι → ℕ) :
    ∑ j, raise i n j = (∑ j, n j) + 1 := by
  simp [raise, Finset.sum_add_distrib]

theorem thermal_raise (z : ι → ℝ) (i : ι) (n : ι → ℕ) :
    thermal z (raise i n) = thermal z n * z i := by
  simp only [thermal, raise, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem occ_induction (p : (ι → ℕ) → Prop) (h0 : p 0)
    (hs : ∀ i n, p n → p (raise i n)) (n : ι → ℕ) : p n := by
  suffices h : ∀ k : ℕ, ∀ m : ι → ℕ, (∑ j, m j) = k → p m from h _ n rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hk
    by_cases hm : ∀ i, m i = 0
    · have ez : m = 0 := funext hm
      exact ez.symm ▸ h0
    · obtain ⟨i, hi⟩ := not_forall.mp hm
      have he := raise_lower i m hi
      have hw := weight_raise i (lower i m)
      rw [he, hk] at hw
      have hl : ∑ j, lower i m j < k := by omega
      exact he ▸ hs i (lower i m) (ih _ hl _ rfl)

def recurrence (z : ι → ℝ) (Y : (ι → ℕ) → (ι → ℕ) → V) : Prop :=
  ∀ i n m, Real.sqrt ((n i : ℝ) + 1) • Y (raise i n) m =
    (z i * Real.sqrt (m i : ℝ)) • Y n (lower i m)

theorem root_cancel {r : ℝ} (hr : 0 < r) {v w : V}
    (h : Real.sqrt r • v = Real.sqrt r • w) : v = w := by
  have h' := congrArg (fun t : V => (Real.sqrt r)⁻¹ • t) h
  simpa only [inv_smul_smul₀ (Real.sqrt_pos.mpr hr).ne'] using h'

omit [Fintype ι] in
theorem empty_column {z : ι → ℝ} {Y : (ι → ℕ) → (ι → ℕ) → V}
    (hy : recurrence z Y) (i : ι) (n m : ι → ℕ) (hm : m i = 0) :
    Y (raise i n) m = 0 := by
  apply root_cancel (r := (n i : ℝ) + 1) (by positivity)
  rw [hy i n m, hm]
  simp

omit [Fintype ι] in
theorem lower_raise (i : ι) (m : ι → ℕ) : lower i (raise i m) = m := by
  funext j
  simp [lower, raise]

theorem fock_blocks [StarAddMonoid V] (z : ι → ℝ) (Y : (ι → ℕ) → (ι → ℕ) → V)
    (hy : recurrence z Y) (ha : ∀ n m, Y n m = star (Y m n)) (n m : ι → ℕ) :
    Y n m = if n = m then thermal z n • Y 0 0 else 0 := by
  revert m
  induction n using occ_induction with
  | h0 =>
    intro m
    by_cases hm : ∀ i, m i = 0
    · have he : m = 0 := funext hm
      simp [he, thermal]
    · obtain ⟨i, hi⟩ := not_forall.mp hm
      have hne : (0 : ι → ℕ) ≠ m := fun h => hi (congrFun h.symm i)
      rw [ite_eq_right hne, ha]
      have hz := empty_column hy i (lower i m) 0 rfl
      rw [raise_lower i m hi] at hz
      rw [hz, star_zero]
  | hs i n ih =>
    intro m
    by_cases hm : m i = 0
    · have hne : raise i n ≠ m := by
        intro he
        have h := congrFun he i
        simp [raise, hm] at h
      rw [ite_eq_right hne, empty_column hy i n m hm]
    · generalize hb : lower i m = b
      have he := raise_lower i m hm
      rw [hb] at he
      rw [← he]
      apply root_cancel (r := (n i : ℝ) + 1) (by positivity)
      rw [hy i n (raise i b), lower_raise, ih b]
      simp only [(raise_inj i).eq_iff]
      split
      · next hn =>
        subst n
        rw [thermal_raise, smul_smul, smul_smul]
        simp only [raise, ite_true, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      · simp

end GaussianOpt
