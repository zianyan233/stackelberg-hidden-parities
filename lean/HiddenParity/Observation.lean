import HiddenParity.Game
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Equality of the complete observation laws off the hidden arm, and exact benchmark. -/
noncomputable section
open Finset
namespace Hidden
variable {m : ℕ}

abbrev Probe (m : ℕ) := {s : Finset (I m) // s.card ≤ m}

def probe (x : Mix m) : Probe m := ⟨active x, budget x⟩

def full (j : Arm m) : Probe m := ⟨j.val, j.property.le⟩

def oracle (γ : ℝ) (j : Arm m) (q : Probe m) (f : Report m → ℝ) : ℝ :=
  avg fun θ => density γ j θ * f (view q.val θ)

def likelihood (γ : ℝ) (j : Arm m) (q : Probe m) (θ : State m) : ℝ :=
  if q.val = j.val then density γ j θ else 1

def value (γ : ℝ) (j : Arm m) (q : Probe m) : ℝ := oracle γ j q payoff

theorem off_arm (γ : ℝ) (j : Arm m) (q : Probe m) (hne : q.val ≠ j.val)
    (f : Report m → ℝ) : oracle γ j q f = avg (fun θ => f (view q.val θ)) := by
  have hns : ¬ j.val ⊆ q.val :=
    fun h => hne (eq_of_subset_of_card_le h (q.property.trans j.property.ge)).symm
  obtain ⟨i, hi, hq⟩ := not_subset.mp hns
  have h := cancel_hidden hi (fun θ => f (view q.val θ))
    (fun θ => congrArg f (view_flip _ hq θ))
  unfold oracle density
  simp only [add_mul, one_mul, mul_assoc, avg_add, avg_smul γ, h, mul_zero, add_zero]

theorem observation (γ : ℝ) (j : Arm m) (q : Probe m) (f : Report m → ℝ) :
    oracle γ j q f = avg (fun θ => likelihood γ j q θ * f (view q.val θ)) := by
  by_cases h : q.val = j.val
  · simp only [likelihood, if_pos h, oracle]
  · rw [off_arm γ j q h]
    simp only [likelihood, if_neg h, one_mul]

theorem likelihood_pos {γ : ℝ} (hγ : 0 ≤ γ) (hc : γ ≤ 1/2)
    (j : Arm m) (q : Probe m) (θ : State m) : 0 < likelihood γ j q θ := by
  unfold likelihood
  split
  · exact density_pos hγ hc j θ
  · norm_num

theorem oracle_mono {γ : ℝ} (hγ : 0 ≤ γ) (hc : γ ≤ 1/2) (j : Arm m) (q : Probe m)
    {f g : Report m → ℝ} (h : ∀ r, f r ≤ g r) : oracle γ j q f ≤ oracle γ j q g :=
  avg_mono fun θ => mul_le_mul_of_nonneg_left (h _) (density_pos hγ hc j θ).le

theorem oracle_scale (γ : ℝ) (j : Arm m) (q : Probe m) (c : ℝ) (f : Report m → ℝ) :
    oracle γ j q (fun r => c * f r) = c * oracle γ j q f := by
  unfold oracle
  rw [← avg_smul]
  apply avg_congr
  intro θ
  ring

theorem value_hit (hm : 0 < m) (γ : ℝ) (j : Arm m) (q : Probe m)
    (h : q.val = j.val) : value γ j q = (3 + γ) / 4 := by
  calc
    _ = avg (fun θ => (3/4) * density γ j θ + (1/4) * (density γ j θ * sign j.val θ)) := by
      apply avg_congr
      intro θ
      rw [payoff_view, h, score, if_neg j.property.ge.not_gt]
      ring
    _ = _ := by rw [avg_add, avg_smul, avg_smul, normalized hm, tilted hm]; ring

theorem value_miss (hm : 0 < m) (γ : ℝ) (j : Arm m) (q : Probe m)
    (h : q.val ≠ j.val) : value γ j q ≤ 3 / 4 := by
  rw [value, off_arm γ j q h]
  simp only [payoff_view]
  rcases lt_or_eq_of_le q.property with hq | hq
  · rw [← avg_const (α := State m) ((3:ℝ)/4)]
    exact avg_mono fun θ => (score_small hq θ).2.le.trans (by norm_num)
  · let a : Arm m := ⟨q.val, hq⟩
    calc
      _ = avg (fun θ => 3/4 + (1/4) * sign a.val θ) := by
        apply avg_congr
        intro θ
        rw [score, if_neg hq.ge.not_gt]
        change (3 + sign a.val θ) / 4 = _
        ring
      _ ≤ _ := by rw [avg_add, avg_const, avg_smul, balanced hm]; norm_num

def miss (j : Arm m) (q : Probe m) : ℝ := if q.val = j.val then 0 else 1

theorem gap (hm : 0 < m) (γ : ℝ) (j : Arm m) (q : Probe m) :
    (γ/4) * miss j q ≤ (3 + γ)/4 - value γ j q := by
  unfold miss
  by_cases h : q.val = j.val
  · rw [if_pos h, value_hit hm γ j q h]
    linarith
  · rw [if_neg h]
    linarith [value_miss hm γ j q h]

theorem optimal (hm : 0 < m) {γ : ℝ} (hg : 0 ≤ γ) (j : Arm m) (x : Mix m) :
    value γ j (probe x) ≤ value γ j (probe (commit hm j)) := by
  rw [value_hit hm γ j (probe (commit hm j)) (active_commit hm j)]
  have h : 0 ≤ miss j (probe x) := by unfold miss; split <;> norm_num
  linarith [gap hm γ j (probe x), mul_nonneg (by positivity : 0 ≤ γ/4) h]

theorem mixed_value (γ : ℝ) (j : Arm m) (x : Mix m) :
    value γ j (probe x) =
      avg (fun θ => density γ j θ * (∑ ℓ, x.mass ℓ * leader ℓ (view (active x) θ))) := by
  simp only [leader_mixed, value, oracle, probe]

/-- The finite information tree after projecting real commitments to active sets. -/
def Plan (m : ℕ) : ℕ → Type
  | 0 => Unit
  | t + 1 => Probe m × (Report m → Plan m t)

instance planFintype (m : ℕ) : (t : ℕ) → Fintype (Plan m t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 => by
    letI := planFintype m t
    exact inferInstanceAs (Fintype (Probe m × (Report m → Plan m t)))

def ask {t : ℕ} (p : Plan m (t+1)) : Probe m := Prod.fst p

def after {t : ℕ} (p : Plan m (t+1)) (a : Report m) : Plan m t := Prod.snd p a

def misses (γ : ℝ) (j : Arm m) : (t : ℕ) → Plan m t → ℝ
  | 0, _ => 0
  | t + 1, p => miss j (ask p) + oracle γ j (ask p) (fun a => misses γ j t (after p a))

def regret (γ : ℝ) (j : Arm m) : (t : ℕ) → Plan m t → ℝ
  | 0, _ => 0
  | t + 1, p => (3 + γ)/4 - value γ j (ask p) +
        oracle γ j (ask p) (fun a => regret γ j t (after p a))

theorem regret_misses (hm : 0 < m) {γ : ℝ} (hg : 0 ≤ γ) (hc : γ ≤ 1/2)
    (j : Arm m) (t : ℕ) (p : Plan m t) :
    (γ/4) * misses γ j t p ≤ regret γ j t p := by
  induction t with
  | zero => simp [misses, regret]
  | succ t ih =>
    rw [misses, regret, mul_add, ← oracle_scale]
    exact add_le_add (gap hm _ _ _) (oracle_mono hg hc _ _ (fun a => ih (after p a)))

abbrev Policy (m : ℕ) := List (Report m) → Mix m

def compress (P : Policy m) : (t : ℕ) → List (Report m) → Plan m t
  | 0, _ => ()
  | t+1, h => (probe (P h), fun a => compress P t (a :: h))

def physical (hm : 0 < m) (γ : ℝ) (j : Arm m) (P : Policy m) :
    ℕ → List (Report m) → ℝ
  | 0, _ => 0
  | t+1, h => value γ j (probe (commit hm j)) -
      value γ j (probe (P h)) +
      avg (fun θ => density γ j θ * physical hm γ j P t (view (active (P h)) θ :: h))

theorem compression (hm : 0 < m) (γ : ℝ) (j : Arm m) (P : Policy m) (t : ℕ)
    (h : List (Report m)) :
    physical hm γ j P t h = regret γ j t (compress P t h) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [physical, regret, value_hit hm γ j (probe (commit hm j)) (active_commit hm j)]
    simp only [compress, ask, after, oracle, ih, probe]

end Hidden
