import VerifiedTalmud.Catalog

namespace Talmud.HairVowBounds
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 1:1:8.
MODELING: Compare the two thirty-day paraphrases before the text fixes the exact number. Treat not less and not more as separate numerical bounds, independently of the opening hair gesture. -/

def lower (days : Nat) := 30≤days

def upper (days : Nat) := days≤30

theorem overlappingCommitments (days : Nat) : lower days ∧ upper days ↔ days=30 := by
  unfold lower upper at *
  grind

theorem whyAGlossIsNeeded (gap : Nat) : 0<gap → gap≤30 → lower (30+gap) ∧ ¬upper (30+gap) ∧ upper (30-gap) ∧ ¬lower (30-gap) := by
  unfold lower upper at *
  grind

end Talmud.HairVowBounds
