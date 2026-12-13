import VerifiedTalmud.Catalog

namespace Talmud.DraggingPouches
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:5:12.
MODELING: Test the apparent counterexample to Abba bar Mamal's position about soft hides. Large pouches normally dragged supply a suggested exception. Hard hides remain open. -/

def soft (p : Person) (lifted : Prop) := p=«rebbi-abba-b-rebbi-mamal» ∧ lifted

def exception (lifted : Prop) (dragged : Prop) (customary : Prop) := lifted ∨ (customary ∧ dragged)

theorem separatingAct (lifted : Prop) (dragged : Prop) (customary : Prop) : exception lifted dragged customary ∧ ¬soft «rebbi-abba-b-rebbi-mamal» lifted ↔ customary ∧ dragged ∧ ¬lifted := by
  unfold soft exception at *
  grind

theorem limitsOfEvidence (lifted : Prop) (customary : Prop) : soft «rebbi-abba-b-rebbi-mamal» lifted → exception lifted True customary ∧ exception lifted False customary := by
  unfold soft exception at *
  grind

end Talmud.DraggingPouches
