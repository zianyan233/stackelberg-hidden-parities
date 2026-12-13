import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform averaging and the parity perturbation on a middle layer. -/
noncomputable section
open Finset
namespace Hidden

abbrev I (m : ℕ) := Fin (2*m)
abbrev State (m : ℕ) := I m → Bool
abbrev Report (m : ℕ) := I m → Option Bool
abbrev Arm (m : ℕ) := {s : Finset (I m) // s.card = m}

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a, f a

section
variable {α β : Type} [Fintype α] [Fintype β]

theorem avg_congr {f g : α → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := by
  rw [funext h]

theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i)) (by positivity)

@[simp] theorem avg_const [Nonempty α] (a : ℝ) : avg (fun _ : α => a) = a := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem avg_add (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, mul_add]

theorem avg_sub (f g : α → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, mul_sub]

theorem avg_smul (a : ℝ) (f : α → ℝ) :
    avg (fun x => a * f x) = a * avg f := by
  simp only [avg, ← mul_sum]
  ring

theorem avg_sum (f : β → α → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  unfold avg
  rw [sum_comm, mul_sum]

end

variable {m : ℕ}

theorem arm_count (m : ℕ) : Fintype.card (Arm m) = Nat.centralBinom m := by
  simp only [Arm, I, Fintype.card_finset_len, Fintype.card_fin, Nat.centralBinom]

theorem at_least_two (hm : 0 < m) : 2 ≤ (Fintype.card (Arm m) : ℝ) := by
  rw [arm_count]
  exact_mod_cast Nat.two_le_centralBinom m hm

def bit (b : Bool) : ℝ := if b then -1 else 1

def sign (s : Finset (I m)) (θ : State m) : ℝ := ∏ i ∈ s, bit (θ i)

theorem sign_sq (s : Finset (I m)) (θ : State m) : sign s θ ^ 2 = 1 := by
  unfold sign
  rw [← prod_pow]
  exact prod_eq_one (fun i _ => by cases θ i <;> norm_num [bit])

theorem sign_cases (s : Finset (I m)) (θ : State m) :
    sign s θ = 1 ∨ sign s θ = -1 := by
  have f := sign_sq s θ
  have g : (sign s θ - 1) * (sign s θ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp g with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

def flip (i : I m) (θ : State m) : State m := fun j => if j = i then !(θ j) else θ j

theorem flip_twice (i : I m) (θ : State m) : flip i (flip i θ) = θ := by
  funext j
  by_cases hj : j = i <;> simp [flip, hj]

def flipEquiv (i : I m) : State m ≃ State m :=
  ⟨flip i, flip i, flip_twice i, flip_twice i⟩

theorem flip_sign {s : Finset (I m)} {i : I m} (hi : i ∈ s) (θ : State m) :
    sign s (flip i θ) = -sign s θ := by
  have he : (∏ j ∈ s.erase i, bit (flip i θ j)) = ∏ j ∈ s.erase i, bit (θ j) := by
    exact prod_congr rfl fun j hj => by simp [flip, (mem_erase.mp hj).1]
  have hi' : bit (flip i θ i) = -bit (θ i) := by simp [flip]; cases θ i <;> simp [bit]
  unfold sign
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun j => bit (θ j)) hi,
    he, hi', neg_mul]

theorem cancel_hidden {s : Finset (I m)} {i : I m} (hi : i ∈ s)
    (f : State m → ℝ) (hf : ∀ θ, f (flip i θ) = f θ) :
    avg (fun θ => sign s θ * f θ) = 0 := by
  have h := (flipEquiv i).sum_comp (fun θ => sign s θ * f θ)
  change (∑ θ, sign s (flip i θ) * f (flip i θ)) = ∑ θ, sign s θ * f θ at h
  simp only [flip_sign hi, hf, neg_mul, sum_neg_distrib] at h
  have hz : (∑ θ, sign s θ * f θ) = 0 := by linarith
  simp [avg, hz]

theorem balanced (hm : 0 < m) (j : Arm m) : avg (sign j.val) = 0 := by
  obtain ⟨i, hi⟩ := card_pos.mp (j.property.symm ▸ hm : 0 < j.val.card)
  simpa using cancel_hidden hi (fun _ => 1) (fun _ => rfl)

def density (γ : ℝ) (j : Arm m) (θ : State m) : ℝ := 1 + γ * sign j.val θ

theorem density_pos {γ : ℝ} (hγ : 0 ≤ γ) (hc : γ ≤ 1/2) (j : Arm m) (θ : State m) :
    0 < density γ j θ := by
  unfold density
  rcases sign_cases j.val θ with h | h <;> rw [h] <;> linarith

theorem normalized (hm : 0 < m) (γ : ℝ) (j : Arm m) : avg (density γ j) = 1 := by
  unfold density
  rw [avg_add, avg_const, avg_smul, balanced hm]
  ring

theorem tilted (hm : 0 < m) (γ : ℝ) (j : Arm m) :
    avg (fun θ => density γ j θ * sign j.val θ) = γ := by
  calc
    _ = avg (fun θ => sign j.val θ + γ) := by
      apply avg_congr; intro θ
      unfold density
      linear_combination γ * sign_sq j.val θ
    _ = γ := by rw [avg_add, avg_const, balanced hm, zero_add]

end Hidden
