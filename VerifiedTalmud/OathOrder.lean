import VerifiedTalmud.Catalog
/-! Shevuot 28b:9–11. DISPUTE: Eifa's initial answers and Avimi's corrections.
MODEL: two future thresholds on the same cumulative consumption. Count effective
prohibitions assuming both thresholds are eventually reached. Past false utterances
are outside this comparison. -/
namespace Talmud.OathOrder
open Catalog

def adds (first second : Nat) : Prop := ∃ n, n < first ∧ second ≤ n

def secondCounts (speaker : Person) (a b : Nat) : Prop :=
  (speaker = «avimi» ∧ adds a b) ∨
  (speaker = «eifa» ∧ ((a = 9 ∧ b = 10)))

theorem stricter (a b : Nat) : adds a b ↔ b < a := by
  unfold adds
  constructor
  · rintro ⟨n, h, k⟩
    omega
  · exact fun h => ⟨b, h, Nat.le_refl _⟩

theorem avimiTest (a b : Nat) : secondCounts «avimi» a b ↔ b < a := by
  have h : «avimi» ≠ «eifa» := by decide
  simp [secondCounts, h, stricter]

theorem ascending : secondCounts «eifa» 9 10 ∧ ¬secondCounts «avimi» 9 10 := by
  rw [avimiTest]
  exact ⟨Or.inr ⟨rfl,rfl,rfl⟩, by decide⟩

theorem descending : secondCounts «avimi» 10 9 ∧ ¬secondCounts «eifa» 10 9 := by
  have h : «eifa» ≠ «avimi» := by decide
  rw [avimiTest]
  simp [secondCounts, h]

theorem uniqueGap (n k : Nat) :
    (k < n + 1 ∧ n ≤ k) ↔ k = n := by omega

end Talmud.OathOrder
