import HiddenParity.Potential

/-! A pathwise likelihood potential, carried inductively through any action-feedback tree. -/
noncomputable section
open Finset
namespace Hidden
variable {m t : ℕ}

def nextWeights (γ : ℝ) (q : Probe m) (w : Arm m → ℝ) (θ : State m) (j : Arm m) : ℝ :=
  w j * likelihood γ j q θ

theorem missed_recursion (γ : ℝ) (p : Plan m (t+1)) (w : Arm m → ℝ) :
    ∑ j, w j * misses γ j (t+1) p =
      (∑ j, w j * miss j (ask p)) +
      avg (fun θ => ∑ j, nextWeights γ (ask p) w θ j *
        misses γ j t (after p (view (ask p).val θ))) := by
  rw [avg_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [misses, mul_add, observation, ← avg_smul]
  simp only [nextWeights, mul_assoc]

theorem weighted (hm : 0 < m) {γ : ℝ} (hg : 0 ≤ γ) (hc : γ ≤ 1/2)
    (t : ℕ) (p : Plan m t) (w : Arm m → ℝ) (hw : ∀ j, 0 < w j) :
    (t:ℝ) * (((Fintype.card (Arm m) : ℝ) - 1)/2) ≤
      (∑ j, w j * misses γ j t p) + (t:ℝ) * (∑ j, pot (w j)) +
        2 * γ^2 * (t:ℝ)^2 := by
  induction t generalizing w with
  | zero => simp [misses]
  | succ t ih =>
    let ww := nextWeights γ (ask p) w
    let tail := fun θ => after p (view (ask p).val θ)
    have hww : ∀ θ j, 0 < ww θ j :=
      fun θ j => mul_pos (hw j) (likelihood_pos hg hc j _ θ)
    have hrec := avg_mono (fun θ : State m => ih (tail θ) (ww θ) (hww θ))
    rw [avg_const, avg_add, avg_add, avg_smul, avg_const] at hrec
    have hcost : avg (fun θ => ∑ j, pot (ww θ j)) ≤ (∑ j, pot (w j)) + 2 * γ^2 :=
      budget_change hm hg hc (ask p) w hw
    have hmul := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) t)
    have hstep := step_bound (ask p) w hw
    rw [missed_recursion, Nat.cast_succ]
    dsimp only [ww, tail] at hrec hmul
    have extra : 0 ≤ 2 * γ^2 * ((t:ℝ) + 1) := by positivity
    linarith

theorem unweighted (hm : 0 < m) {γ : ℝ} (hg : 0 ≤ γ) (hc : γ ≤ 1/2)
    (t : ℕ) (p : Plan m t) :
    (t:ℝ) * (((Fintype.card (Arm m) : ℝ) - 1)/2) ≤
      (∑ j, misses γ j t p) + 2 * γ^2 * (t:ℝ)^2 := by
  simpa [pot] using weighted hm hg hc t p (fun _ => 1) (fun _ => one_pos)

theorem many_misses (hm : 0 < m) {γ : ℝ} (hg : 0 ≤ γ) (hc : γ ≤ 1/2)
    (t : ℕ) (hsmall : 16 * γ^2 * (t:ℝ) ≤ (Fintype.card (Arm m) : ℝ))
    (p : Plan m t) :
    (Fintype.card (Arm m) : ℝ) * ((t:ℝ)/8) ≤ ∑ j, misses γ j t p := by
  have ha := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) t)
  have hb := mul_le_mul_of_nonneg_right (at_least_two hm) (Nat.cast_nonneg (α := ℝ) t)
  linarith [unweighted hm hg hc t p]

theorem aggregate (hm : 0 < m) {γ : ℝ} (hg : 0 ≤ γ) (hc : γ ≤ 1/2)
    (t : ℕ) (hsmall : 16 * γ^2 * (t:ℝ) ≤ (Fintype.card (Arm m) : ℝ))
    (p : Plan m t) :
    (Fintype.card (Arm m) : ℝ) * (γ * (t:ℝ)/32) ≤ ∑ j, regret γ j t p := by
  calc
    _ = (γ/4) * ((Fintype.card (Arm m) : ℝ) * ((t:ℝ)/8)) := by ring
    _ ≤ (γ/4) * ∑ j, misses γ j t p :=
      mul_le_mul_of_nonneg_left (many_misses hm hg hc t hsmall p) (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => regret_misses hm hg hc j t p

/-- A distribution over the finite set of all projected action-only decision trees. -/
structure Learner (m t : ℕ) where
  prob : Plan m t → ℝ
  pos : ∀ p, 0 ≤ prob p
  total : ∑ p, prob p = 1

def expected (D : Learner m t) (γ : ℝ) (j : Arm m) : ℝ :=
  ∑ p, D.prob p * regret γ j t p

theorem randomized (hm : 0 < m) {γ : ℝ} (hg : 0 ≤ γ) (hc : γ ≤ 1/2)
    (t : ℕ) (hsmall : 16 * γ^2 * (t:ℝ) ≤ (Fintype.card (Arm m) : ℝ))
    (D : Learner m t) :
    ∃ j, γ * (t:ℝ)/32 ≤ expected D γ j := by
  have hav : (Fintype.card (Arm m) : ℝ) * (γ * (t:ℝ)/32) ≤ ∑ j, expected D γ j := by
    unfold expected
    rw [sum_comm]
    calc
      _ = ∑ p, D.prob p * ((Fintype.card (Arm m) : ℝ) * (γ * (t:ℝ)/32)) := by
            rw [← sum_mul, D.total, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro p _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (aggregate hm hg hc t hsmall p) (D.pos p)
  by_contra! h
  have hpos : 0 < Fintype.card (Arm m) := by
    rw [arm_count]
    exact Nat.centralBinom_pos _
  have hlt := sum_lt_sum_of_nonempty
    (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos)) (fun j _ => h j)
  rw [sum_const, card_univ, nsmul_eq_mul] at hlt
  exact hav.not_gt hlt

end Hidden
