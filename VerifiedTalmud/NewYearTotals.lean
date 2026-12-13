import VerifiedTalmud.Catalog

namespace Talmud.NewYearTotals
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 1:4:5.
MODELING: Compare the school counts cited for New Year, excluding any inference from number to required wording. -/

def schedule (morning : Nat) (musaf : Nat) (shammaiSchool : Prop) := (shammaiSchool ∧ morning=8 ∧ musaf=10) ∨ (¬shammaiSchool ∧ morning=7 ∧ musaf=9)

theorem stableAddition (morning : Nat) (musaf : Nat) (shammaiSchool : Prop) : schedule morning musaf shammaiSchool → musaf=morning+2 := by
  unfold schedule at *
  grind

theorem elevenTest (morning : Nat) (musaf : Nat) (shammaiSchool : Prop) : schedule morning musaf shammaiSchool → (musaf+1=11 ↔ shammaiSchool) := by
  unfold schedule at *
  grind

end Talmud.NewYearTotals
