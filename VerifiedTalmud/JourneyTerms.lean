import VerifiedTalmud.Catalog

namespace Talmud.JourneyTerms
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:5:1–3.
MODELING: Keep journey days separate from the number of terms in the annual formula. For Judah’s report of completion, test the two explicit year counts as hypotheses. Do not assign either count to Judah or decide what an unspecified year means. -/

def journey (days : Nat) := max 30 days
def compatible (reporter : Person) (solar : Bool) (completed : Nat) :=
  reporter = «rabbi-yehudah-b-ilai» ∧ completed = if solar then 365 else 354

theorem floorEffect (a b : Nat) :
    journey a = journey b ↔ a = b ∨ (a ≤ 30 ∧ b ≤ 30) := by
  unfold journey
  omega

theorem endpoint (n : Nat) :
    (∃ s, compatible «rabbi-yehudah-b-ilai» s n) ↔ n = 354 ∨ n = 365 := by
  simp [compatible]

theorem observation (n : Nat) (s t : Bool)
    (a : compatible «rabbi-yehudah-b-ilai» s n)
    (b : compatible «rabbi-yehudah-b-ilai» t n) : s = t := by
  cases s <;> cases t <;> simp [compatible] at * <;> omega

theorem incompleteEvidence :
    (∃ n, compatible «rabbi-yehudah-b-ilai» true n) ∧
    (∃ n, compatible «rabbi-yehudah-b-ilai» false n) ∧
    (∀ a b, compatible «rabbi-yehudah-b-ilai» true a →
      compatible «rabbi-yehudah-b-ilai» false b → a = b+11) := by
  simp [compatible]

end Talmud.JourneyTerms
