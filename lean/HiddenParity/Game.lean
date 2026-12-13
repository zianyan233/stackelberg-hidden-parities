import HiddenParity.Finite

/-! The action-only instance: one leader action per follower.
All ties are resolved by the unique joint response best for the leader. -/
noncomputable section
open Finset
namespace Hidden
variable {m : ℕ}

structure Mix (m : ℕ) where
  mass : I m → ℝ
  pos : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def cutoff (m : ℕ) : ℝ := 2 / (2 * (m:ℝ) + 1)

theorem cutoff_pos (m : ℕ) : 0 < cutoff m := by unfold cutoff; positivity

theorem cutoff_le (hm : 0 < m) : cutoff m ≤ 1 := by
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  unfold cutoff
  rw [div_le_iff₀ (by positivity)]
  linarith

def active (x : Mix m) : Finset (I m) := univ.filter fun i => cutoff m ≤ x.mass i

@[simp] theorem mem_active (x : Mix m) (i : I m) :
    i ∈ active x ↔ cutoff m ≤ x.mass i := by simp [active]

theorem budget (x : Mix m) : (active x).card ≤ m := by
  have h : ((active x).card : ℝ) * cutoff m ≤ 1 := by
    calc
      _ = ∑ _i ∈ active x, cutoff m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ active x, x.mass i :=
        sum_le_sum fun i hi => (mem_active x i).mp hi
      _ ≤ ∑ i, x.mass i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => x.pos i)
      _ = _ := x.total
  by_contra! hbad
  have hbad' : (m:ℝ) + 1 ≤ ((active x).card:ℝ) := by exact_mod_cast hbad
  unfold cutoff at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  linarith

def commit (hm : 0 < m) (j : Arm m) : Mix m where
  mass i := if i ∈ j.val then (m:ℝ)⁻¹ else 0
  pos i := by split <;> positivity
  total := by
    have hn : (m:ℝ) ≠ 0 := by positivity
    rw [← sum_filter]
    have h : univ.filter (fun i => i ∈ j.val) = j.val := by ext; simp
    rw [h, sum_const, nsmul_eq_mul, j.property, mul_inv_cancel₀ hn]

theorem active_commit (hm : 0 < m) (j : Arm m) : active (commit hm j) = j.val := by
  ext i
  rw [mem_active]
  by_cases hi : i ∈ j.val
  · simp only [commit, hi, if_true, iff_true, cutoff, inv_eq_one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · simp only [commit, hi, if_false, iff_false]
    exact not_le.mpr (cutoff_pos m)

def view (s : Finset (I m)) (θ : State m) : Report m :=
  fun i => if i ∈ s then some (θ i) else none

def positions (r : Report m) : Finset (I m) := univ.filter fun i => r i ≠ none

def bits (r : Report m) : State m := fun i => (r i).getD false

@[simp] theorem mem_positions (r : Report m) (i : I m) :
    i ∈ positions r ↔ r i ≠ none := by simp [positions]

@[simp] theorem positions_view (s : Finset (I m)) (θ : State m) :
    positions (view s θ) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [view, hi]

theorem view_flip (s : Finset (I m)) {i : I m} (hi : i ∉ s) (θ : State m) :
    view s (flip i θ) = view s θ := by
  funext j
  by_cases hj : j = i
  · subst j; simp [view, hi]
  · simp [view, flip, hj]

def score (s : Finset (I m)) (θ : State m) : ℝ :=
  if s.card < m then (s.card : ℝ) / (4*m) else (3 + sign s θ) / 4

def payoff (r : Report m) : ℝ := score (positions r) (bits r)

theorem score_small {s : Finset (I m)} (hs : s.card < m) (θ : State m) :
    0 ≤ score s θ ∧ score s θ < 1 / 4 := by
  have hm : 0 < m := Nat.zero_lt_of_lt hs
  have hs' : (s.card:ℝ) < (m:ℝ) := by exact_mod_cast hs
  rw [score, if_pos hs]
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem score_full {s : Finset (I m)} (hs : m ≤ s.card) (θ : State m) :
    1 / 2 ≤ score s θ ∧ score s θ ≤ 1 := by
  rw [score, if_neg hs.not_gt]
  rcases sign_cases s θ with h | h <;> rw [h] <;> norm_num

theorem payoff_range (r : Report m) : 0 ≤ payoff r ∧ payoff r ≤ 1 := by
  unfold payoff
  rcases lt_or_ge (positions r).card m with h | h
  · obtain ⟨h1, h2⟩ := score_small h (bits r)
    exact ⟨h1, by linarith⟩
  · obtain ⟨h1, h2⟩ := score_full h (bits r)
    exact ⟨by linarith, h2⟩

theorem score_strict {s t : Finset (I m)} (hst : s.card < t.card)
    (ht : t.card ≤ m) (θ φ : State m) : score s θ < score t φ := by
  rcases lt_or_eq_of_le ht with h | h
  · have hm : 0 < m := Nat.zero_lt_of_lt h
    rw [score, if_pos (hst.trans h), score, if_pos h]
    exact div_lt_div_of_pos_right (by exact_mod_cast hst) (by positivity)
  · exact (score_small (lt_of_lt_of_eq hst h) θ).2.trans_le
      ((by norm_num : (1:ℝ)/4 ≤ 1/2).trans (score_full h.ge φ).1)

theorem payoff_view (s : Finset (I m)) (θ : State m) : payoff (view s θ) = score s θ := by
  have h : sign s (bits (view s θ)) = sign s θ :=
    prod_congr rfl fun i hi => by simp [bits, view, hi]
  simp only [payoff, positions_view, score, h]

def leader (_ℓ : I m) (r : Report m) : ℝ := payoff r

theorem leader_mixed (x : Mix m) (a : Report m) :
    ∑ ℓ, x.mass ℓ * leader ℓ a = payoff a := by
  simp only [leader, ← sum_mul, x.total, one_mul]

def follower (i ℓ : I m) (a : Option Bool) (b : Bool) : ℝ :=
  if a = none then cutoff m else if a = some b ∧ i = ℓ then 1 else 0

theorem follower_range (hm : 0 < m) (i ℓ : I m) (a : Option Bool) (b : Bool) :
    0 ≤ follower i ℓ a b ∧ follower i ℓ a b ≤ 1 := by
  unfold follower
  split
  · exact ⟨(cutoff_pos m).le, cutoff_le hm⟩
  · split <;> norm_num

def utility (x : Mix m) (i : I m) (a : Option Bool) (b : Bool) : ℝ :=
  ∑ ℓ, x.mass ℓ * follower i ℓ a b

@[simp] theorem utility_none (x : Mix m) (i : I m) (b : Bool) :
    utility x i none b = cutoff m := by
  simp [utility, follower, ← sum_mul, x.total]

@[simp] theorem utility_some (x : Mix m) (i : I m) (b c : Bool) :
    utility x i (some c) b = if c = b then x.mass i else 0 := by
  by_cases h : c = b
  · simp [utility, follower, h]
  · simp [utility, follower, h]

def Best (x : Mix m) (θ : State m) (r : Report m) : Prop :=
  ∀ i a, utility x i a (θ i) ≤ utility x i (r i) (θ i)

theorem view_best (x : Mix m) (θ : State m) : Best x θ (view (active x) θ) := by
  intro i a
  by_cases hi : cutoff m ≤ x.mass i
  · cases a with
    | none => simp [view, hi]
    | some b =>
      simp only [view, mem_active, if_pos hi, utility_some, if_true]
      split
      · exact le_rfl
      · exact x.pos i
  · cases a with
    | none => simp [view, hi]
    | some b =>
      simp only [view, mem_active, if_neg hi, utility_some, utility_none]
      split
      · exact (not_le.mp hi).le
      · exact (cutoff_pos m).le

theorem reported {x : Mix m} {θ : State m} {r : Report m}
    (h : Best x θ r) {i : I m} (hi : i ∈ positions r) :
    i ∈ active x ∧ r i = some (θ i) := by
  have b := h i none
  have hne := (mem_positions r i).mp hi
  cases hr : r i with
  | none => contradiction
  | some c =>
    rw [hr, utility_none, utility_some] at b
    by_cases he : c = θ i
    · rw [if_pos he] at b
      exact ⟨(mem_active x i).mpr b, congrArg some he⟩
    · rw [if_neg he] at b
      exact ((cutoff_pos m).not_ge b).elim

theorem unique_favorable {x : Mix m} {θ : State m} {r : Report m}
    (hr : Best x θ r) (hne : r ≠ view (active x) θ) :
    payoff r < payoff (view (active x) θ) := by
  have hsub : positions r ⊆ active x := fun _ hi => (reported hr hi).1
  have hproper : positions r ≠ active x := by
    intro he
    apply hne
    funext i
    by_cases hi : i ∈ positions r
    · simp only [view, if_pos (hsub hi), (reported hr hi).2]
    · have h0 : r i = none := by simpa using hi
      have hi' : i ∉ active x := he ▸ hi
      simp [view, hi', h0]
  have hlt : (positions r).card < (active x).card :=
    lt_of_not_ge (fun h => hproper (eq_of_subset_of_card_le hsub h))
  rw [payoff, payoff_view]
  exact score_strict hlt (budget x) _ _

end Hidden
