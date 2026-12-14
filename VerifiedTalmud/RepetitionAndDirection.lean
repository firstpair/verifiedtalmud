import VerifiedTalmud.Catalog

namespace Talmud.RepetitionAndDirection
open Catalog

/- SOURCE: Bava Metzia 31a:17–18.
MODELING: Compare the proposed limit of two with Rava's explicitly illustrated reach through one hundred and the added student-to-teacher direction. No upper limit beyond that illustration is asserted. -/

def shortRule (times : Nat) (student : Prop) := 1≤times ∧ times≤2 ∧ ¬student

def wide (p : Person) (times : Nat) := p=rava ∧ 1≤times ∧ times≤100

theorem twoAxes (times : Nat) (student : Prop) : shortRule times student → wide rava times := by
  unfold shortRule wide at *
  grind

theorem newCases (times : Nat) (student : Prop) : wide rava times → (¬shortRule times student ↔ student ∨ 3≤times) := by
  unfold shortRule wide at *
  grind

end Talmud.RepetitionAndDirection
