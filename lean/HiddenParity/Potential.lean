import HiddenParity.Observation

/-! One-step lower bound and information budget with no information inequality as a premise. -/
noncomputable section
open Finset
namespace Hidden

def pot (w : ℝ) : ℝ := w - 1 - Real.log w

theorem pot_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ pot w :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hw)

theorem pot_miss {w : ℝ} (hw : 0 < w) : (1:ℝ)/2 ≤ w + pot w := by
  have h := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hw)
  rw [Real.log_mul (by norm_num) hw.ne'] at h
  have hi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at hi
  unfold pot
  linarith

theorem log_lower {a : ℝ} (ha : -(1/2) ≤ a) :
    a - 2 * a ^ 2 ≤ Real.log (1 + a) := by
  have hp : 0 < 1+a := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h' : (1+a)⁻¹ ≤ 1 - a + 2 * a^2 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1 + 2*a by linarith)]
  linarith

theorem pot_increment {w a : ℝ} (hw : 0 < w) (ha : -(1/2) ≤ a) :
    pot (w * (1+a)) ≤ (pot w + 2 * a^2) + (w-1)*a := by
  have hp : 0 < 1+a := by linarith
  unfold pot
  rw [Real.log_mul hw.ne' hp.ne']
  linarith [log_lower ha]

variable {m : ℕ}

def hit (j : Arm m) (q : Probe m) : ℝ := if q.val = j.val then 1 else 0

theorem one_hit (q : Probe m) : ∑ j : Arm m, hit j q ≤ 1 := by
  by_cases h : ∃ j : Arm m, q.val = j.val
  · obtain ⟨j, hj⟩ := h
    rw [sum_eq_single j]
    · simp [hit, hj]
    · intro i _ hne
      exact if_neg (fun hi => hne (Subtype.ext (hi.symm.trans hj)))
    · simp
  · push Not at h
    simp [hit, h]

theorem step_bound (q : Probe m) (w : Arm m → ℝ) (hw : ∀ j, 0 < w j) :
    ((Fintype.card (Arm m) : ℝ) - 1) / 2 ≤
      (∑ j, w j * miss j q) + ∑ j, pot (w j) := by
  have h : ∑ j : Arm m, (1/2 - (1/2) * hit j q) ≤
      ∑ j, (w j * miss j q + pot (w j)) := by
    apply sum_le_sum
    intro j _
    by_cases hj : q.val = j.val
    · simpa [hit, miss, hj] using pot_nonneg (hw j)
    · simpa [hit, miss, hj] using pot_miss (hw j)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at h
  linarith [one_hit q]

theorem change_bound (hm : 0 < m) {γ w : ℝ} (hg : 0 ≤ γ) (hc : γ ≤ 1/2)
    (q : Probe m) (j : Arm m) (hw : 0 < w) :
    avg (fun θ => pot (w * likelihood γ j q θ)) ≤ pot w + 2 * γ^2 * hit j q := by
  by_cases he : q.val = j.val
  · simp only [likelihood, he, if_true, density, hit, mul_one]
    calc
      _ ≤ avg (fun θ => (pot w + 2*γ^2) + ((w-1)*γ) * sign j.val θ) := by
        apply avg_mono
        intro θ
        have h : -(1/2) ≤ γ * sign j.val θ := by
          rcases sign_cases j.val θ with h | h <;> rw [h] <;> linarith
        have ht := pot_increment hw h
        rw [mul_pow, sign_sq, mul_one, ← mul_assoc] at ht
        exact ht
      _ = _ := by rw [avg_add, avg_const, avg_smul, balanced hm]; ring
  · simp [likelihood, hit, he]

theorem budget_change (hm : 0 < m) {γ : ℝ} (hg : 0 ≤ γ) (hc : γ ≤ 1/2)
    (q : Probe m) (w : Arm m → ℝ) (hw : ∀ j, 0 < w j) :
    avg (fun θ => ∑ j, pot (w j * likelihood γ j q θ)) ≤
      (∑ j, pot (w j)) + 2 * γ^2 := by
  rw [avg_sum]
  calc
    _ ≤ ∑ j, (pot (w j) + 2*γ^2 * hit j q) :=
      sum_le_sum (fun j _ => change_bound hm hg hc q j (hw j))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (one_hit q))

end Hidden
