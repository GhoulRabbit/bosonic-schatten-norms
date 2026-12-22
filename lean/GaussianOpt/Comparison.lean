import GaussianOpt.Variational

noncomputable section
open scoped RealInnerProductSpace
namespace GaussianOpt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {ι : Type*} [Fintype ι]
variable {D : ι → Type*} [∀ i, NormedAddCommGroup (D i)] [∀ i, InnerProductSpace ℝ (D i)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Face

/-! The compression implication below isolates precisely the external
reciprocal-secant comparison. We derive all four of its hypotheses. -/

def four (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H) : Prop :=
  ∀ x j, ∑ i, qf ((T i).w j) ((E i).pull x) ≤ ‖x‖ ^ 2

def bound (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H) : Prop :=
  ∀ x, ∑ i, qf (T i).k ((E i).pull x) ≤ ‖x‖ ^ 2

def dominates (S : Spectrum V) (P : Pairing V H)
    (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H) : Prop :=
  ∀ x j, ∑ i, qf ((T i).w j) ((E i).pull x) ≤ P.loss x + qf (S.w j) (P.pull x)

def secantComparison (S : Spectrum V) (T : ∀ i, Spectrum (D i))
    (W : ∀ i, V →ₗ[ℝ] D i) : Prop :=
  (∀ z j, ∑ i, qf ((T i).w j) (W i z) ≤ qf (S.w j) z) →
    ∀ z, ∑ i, qf (T i).R (W i z) ≤ qf S.R z

theorem qf_add (U V : H →ₗ[ℝ] H) (x : H) : qf (U+V) x = qf U x + qf V x := by
  simp only [qf, LinearMap.add_apply, inner_add_right]

theorem average_of_min (S : Spectrum H) (hs : S.realizes) (x : H) :
    4 * qf S.k x ≤ qf S.f x + qf S.g x := by
  simpa only [Spectrum.trial, smul_zero, sub_zero, add_zero, qf, inner_zero_left,
    mul_zero] using (hs x).1 0

theorem compare_small (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H)
    (h : four T E) (av : ∀ i (x : D i), 4 * qf (T i).k x ≤
     qf (T i).f x + qf (T i).g x) : bound T E := by
  intro x
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => av i ((E i).pull x))
  simp only [Spectrum.f, Spectrum.g, qf_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hall
  linarith only [hall, h x A, h x N, h x B, h x M]

theorem compare_shift (S : Spectrum V) (P : Pairing V H)
    (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H)
    (h : dominates S P T E) (x : H) (j l : Face) :
    ∑ i, qf ((T i).w j + (T i).w l) ((E i).pull x) ≤
      2 * P.loss x + qf (S.w j + S.w l) (P.pull x) := by
  simp only [qf_add, Finset.sum_add_distrib]
  linarith only [h x j, h x l]

theorem compare_min (S : Spectrum V) (P : Pairing V H)
    (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H)
    (hs : S.realizes) (ht : ∀ i, (T i).realizes) (h : dominates S P T E)
    (li : secantComparison S T (fun i => (E i).pull.comp P.embed)) (x : H) :
    ∑ i, qf (T i).k ((E i).pull x) ≤ P.loss x + qf S.k (P.pull x) := by
  have hc : ∀ z j, ∑ i, qf ((T i).w j) (((E i).pull.comp P.embed) z)
      ≤ qf (S.w j) z := by
    intro z j
    simpa only [LinearMap.comp_apply, P.loss_embed, zero_add, P.left] using h (P.embed z) j
  obtain ⟨z, hz⟩ := (hs (P.pull x)).2
  have hr := li hc z
  have hf := compare_shift S P T E h (x - P.embed ((2:ℝ) • z)) A N
  have hg := compare_shift S P T E h (x + P.embed ((2:ℝ) • z)) B M
  rw [P.loss_sub, map_sub, P.left] at hf
  rw [P.loss_add, map_add, P.left] at hg
  have ht' := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (ht i ((E i).pull x)).1 ((E i).pull (P.embed z)))
  simp only [Spectrum.trial, Spectrum.f, Spectrum.g, Finset.sum_add_distrib,
    ← Finset.mul_sum, LinearMap.comp_apply, map_sub, map_add, map_smul] at ht' hz hr hf hg
  linarith only [ht', hz, hf, hg, hr]

end GaussianOpt
