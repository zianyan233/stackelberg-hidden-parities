import HiddenParity.Adaptive

/-! Uniform finite-horizon lower bound, and failure of every polynomial prefactor. -/
noncomputable section
open Filter
namespace Hidden

def scale (m t : ℕ) : ℝ := min (t:ℝ) (Real.sqrt ((Nat.centralBinom m : ℝ) * t))

def tilt (m t : ℕ) : ℝ := scale m t / (4*(t:ℝ))

variable {m t : ℕ}

theorem scale_pos (m : ℕ) (ht : 0 < t) : 0 < scale m t := by
  have h := Nat.centralBinom_pos m
  unfold scale
  positivity

theorem tilt_bounds (m : ℕ) (ht : 0 < t) : 0 < tilt m t ∧ tilt m t ≤ 1/4 := by
  unfold tilt
  refine ⟨div_pos (scale_pos m ht) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact (min_le_left _ _).trans (by linarith)

theorem tilt_budget (m : ℕ) (ht : 0 < t) :
    16 * tilt m t ^ 2 * (t:ℝ) ≤ (Fintype.card (Arm m) : ℝ) := by
  have hs : scale m t ≤ Real.sqrt ((Nat.centralBinom m : ℝ) * t) :=
    min_le_right _ _
  have hs2 := (sq_le_sq₀ (scale_pos m ht).le (Real.sqrt_nonneg _)).2 hs
  rw [Real.sq_sqrt (by positivity)] at hs2
  rw [arm_count]
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  calc
    _ = scale m t ^ 2 / (t:ℝ) := by unfold tilt; field_simp; ring
    _ ≤ _ := (div_le_iff₀ hp).mpr hs2

/-- For each action-only learner there is one fixed full-support distribution
    producing the claimed expected regret, with fresh draws at every round. -/
theorem lower_bound (hm : 0 < m) (ht : 0 < t) (D : Learner m t) :
    ∃ j, scale m t / 128 ≤ expected D (tilt m t) j := by
  obtain ⟨hg, hc⟩ := tilt_bounds m ht
  obtain ⟨j, hj⟩ := randomized hm hg.le (hc.trans (by norm_num)) t (tilt_budget m ht) D
  refine ⟨j, le_trans (le_of_eq ?_) hj⟩
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  unfold tilt
  field_simp
  ring

theorem diagonal (hm : 0 < m) (D : Learner m (Nat.centralBinom m)) :
    ∃ j, (Nat.centralBinom m : ℝ) / 128 ≤ expected D (1/4) j := by
  have hp : 0 < (Nat.centralBinom m : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hs : scale m (Nat.centralBinom m) = (Nat.centralBinom m : ℝ) := by
    rw [scale, Real.sqrt_mul_self hp.le, min_self]
  have ht : tilt m (Nat.centralBinom m) = 1/4 := by
    rw [tilt, hs]
    field_simp
  simpa only [hs, ht] using lower_bound hm (Nat.centralBinom_pos m) D

theorem dominates {C : ℝ} (hC : 0 < C) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, 128 * C * (m:ℝ)^d < Real.sqrt (Nat.centralBinom m) := by
  have hn := (tendsto_pow_const_div_const_pow_of_one_lt (2*d+1)
    (show (1:ℝ) < 4 by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (128 * C)^2 by positivity))
  filter_upwards [eventually_ge_atTop 4, hn] with m hm h
  have hf : (4:ℝ)^m < (m:ℝ) * (Nat.centralBinom m : ℝ) := by
    exact_mod_cast Nat.four_pow_lt_mul_centralBinom m hm
  change (m:ℝ)^(2*d+1) / 4^m < 1 / (128 * C)^2 at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h
  apply (Real.lt_sqrt (by positivity)).2
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) m)
  calc
    _ = (m:ℝ)^(2*d+1) * (128*C)^2 := by rw [pow_succ (m:ℝ) (2*d), mul_comm 2 d, pow_mul]; ring
    _ < _ := h.trans hf

/-- No bound C m^d sqrt(T) holds uniformly, even with a fixed tilt of 1/4.
    This quantifies over arbitrary mixtures of adaptive observation trees. -/
theorem no_polynomial {C : ℝ} (hC : 0 < C) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ D : Learner m (Nat.centralBinom m),
      ∃ j, C * (m:ℝ)^d * Real.sqrt (Nat.centralBinom m) < expected D (1/4) j := by
  filter_upwards [eventually_ge_atTop 1, dominates hC d] with m hm h
  intro D
  obtain ⟨j, hj⟩ := diagonal hm D
  have hp : 0 < (Nat.centralBinom m : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have hl := mul_lt_mul_of_pos_right h (Real.sqrt_pos.mpr hp)
  rw [Real.mul_self_sqrt hp.le] at hl
  exact ⟨j, lt_of_lt_of_le (by linarith) hj⟩

end Hidden
