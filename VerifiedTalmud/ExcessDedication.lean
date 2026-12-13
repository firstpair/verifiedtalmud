import VerifiedTalmud.Catalog

namespace Talmud.ExcessDedication
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 5:1:5.
MODELING: Compare mistaken selection of one against zero debt and of two against one for the parallel tax and offering questions. Count surplus only without deciding collective designation. -/

def caseTest (selected : Nat) (owed : Nat) (extra : Nat) := ((selected=1 ∧ owed=0) ∨ (selected=2 ∧ owed=1)) ∧ selected=owed+extra

theorem sameSurplus (selected : Nat) (owed : Nat) (extra : Nat) : caseTest selected owed extra → extra=1 := by
  unfold caseTest at *
  grind

theorem differentCoverage (selected : Nat) (owed : Nat) (extra : Nat) : caseTest selected owed extra → (extra=selected ↔ owed=0) := by
  unfold caseTest at *
  grind

end Talmud.ExcessDedication
