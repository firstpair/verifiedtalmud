import VerifiedTalmud.Catalog

namespace Talmud.OnePostDirection
open Catalog

/- SOURCE: Menachot 34a:5–8.
MODELING: Pappa challenges a left-only application of Meir's rule. Compare the proposed right requirement with an unrestricted one-post reading and a two-post criterion. Hold other doorway conditions fixed. -/

def anyPost (left : Prop) (right : Prop) := left ∨ right

def rightTest (p : Person) (right : Prop) := p=«rav-pappa» ∧ right

def both (left : Prop) (right : Prop) := left ∧ right

theorem leftAlone (left : Prop) (right : Prop) : anyPost left right ∧ ¬rightTest «rav-pappa» right ↔ left ∧ ¬right := by
  unfold anyPost rightTest at *
  grind

theorem rightAlone (left : Prop) (right : Prop) : rightTest «rav-pappa» right ∧ ¬both left right ↔ right ∧ ¬left := by
  unfold rightTest both at *
  grind

end Talmud.OnePostDirection
