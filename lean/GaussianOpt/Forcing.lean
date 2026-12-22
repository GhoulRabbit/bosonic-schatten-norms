import GaussianOpt.Comparison

noncomputable section
open scoped RealInnerProductSpace
namespace GaussianOpt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {ι : Type*} [Fintype ι]
variable {D : ι → Type*} [∀ i, NormedAddCommGroup (D i)] [∀ i, InnerProductSpace ℝ (D i)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! From the comparison on the ambient space to the Gram estimate
and exclusion of a nonzero solution to the fixed-point system.
The maps U below stand for Q^{-1}. -/

theorem insert_large (S S' : Spectrum V) (P : Pairing V H)
    (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H)
    (hs : S.realizes) (ht : ∀ i, (T i).realizes)
    (comp : ∀ z j, qf (S.w j) z + qf (S'.w j) z = ‖z‖^2)
    (kc : ∀ z, qf S.k z + qf S'.k z = ‖z‖^2)
    (h : ∀ x j, ∑ i, qf ((T i).w j) ((E i).pull x) + qf (S'.w j) (P.pull x) ≤ ‖x‖^2)
    (li : secantComparison S T (fun i => (E i).pull.comp P.embed)) (x : H) :
    ∑ i, qf (T i).k ((E i).pull x) + qf S'.k (P.pull x) ≤ ‖x‖^2 := by
  have hdom : dominates S P T E := by
    intro y j
    unfold Pairing.loss
    linarith only [h y j, comp (P.pull y) j]
  have hm := compare_min S P T E hs ht hdom li x
  unfold Pairing.loss at hm
  linarith only [hm, kc (P.pull x)]

def strictPositive (U : H →ₗ[ℝ] H) : Prop := ∀ x, x ≠ 0 → 0 < qf U x

theorem inverse_form (K U : H →ₗ[ℝ] H) (hs : symmetric K) (hp : positive K)
    (hi : ∀ v, K (v + U v) = v) (x v : H) :
    2 * ⟪v,x⟫ ≤ qf K x + (‖v‖^2 + qf U v) := by
  have hh := hp (x - (v + U v))
  rw [qf_sub _ hs, hi] at hh
  have hu : qf K (v + U v) = ‖v‖^2 + qf U v := by
    unfold qf
    rw [hi, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm v (U v)]
  rw [hu, real_inner_comm v x] at hh
  linarith only [hh]

def stack (E : ∀ i, Pairing (D i) H) (v : ∀ i, D i) : H :=
  ∑ i, (E i).embed (v i)

theorem stack_norm (E : ∀ i, Pairing (D i) H) (v : ∀ i, D i) :
    ∑ i, ⟪v i, (E i).pull (stack E v)⟫ = ‖stack E v‖^2 := by
  calc
    _ = ∑ i, ⟪(E i).embed (v i), stack E v⟫ := by
      apply Finset.sum_congr rfl
      exact fun i _ => ((E i).adjoint _ _).symm
    _ = _ := by rw [← sum_inner, ← real_inner_self_eq_norm_sq]; rfl

theorem gram (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H)
    (U : ∀ i, D i →ₗ[ℝ] D i) (hs : ∀ i, symmetric (T i).k)
    (hp : ∀ i, positive (T i).k)
    (hi : ∀ i v, (T i).k (v + U i v) = v)
    (h : bound T E) (v : ∀ i, D i) :
    ‖stack E v‖^2 ≤ ∑ i, (‖v i‖^2 + qf (U i) (v i)) := by
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => inverse_form (T i).k (U i) (hs i) (hp i) (hi i)
      ((E i).pull (stack E v)) (v i))
  rw [← Finset.mul_sum, stack_norm, Finset.sum_add_distrib] at he
  linarith only [he, h (stack E v)]

theorem force_zero (E : ∀ i, Pairing (D i) H)
    (U : ∀ i, D i →ₗ[ℝ] D i) (hu : ∀ i, strictPositive (U i))
    (v : ∀ i, D i) {eps : ℝ} (he : 0 < eps)
    (h : ‖stack E v‖^2 ≤ ∑ i, (‖v i‖^2 + qf (U i) (v i)))
    (hv : ∀ i, (E i).pull (stack E v) = v i + (1 + eps) • U i (v i)) :
    ∀ i, v i = 0 := by
  intro i
  by_contra hi
  have hp : 0 < ∑ j, qf (U j) (v j) := by
    refine Finset.sum_pos' ?_ ⟨i, Finset.mem_univ _, hu i (v i) hi⟩
    intro j _
    by_cases hj : v j = 0
    · simp only [hj, qf, inner_zero_left, le_refl]
    · exact (hu j (v j) hj).le
  have hh := stack_norm E v
  simp only [hv, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    Finset.sum_add_distrib, ← Finset.mul_sum, qf] at hh h hp
  linarith only [hh, h, mul_pos he hp]

end GaussianOpt
