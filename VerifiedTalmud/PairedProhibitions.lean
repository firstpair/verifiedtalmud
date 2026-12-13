import VerifiedTalmud.Catalog

namespace Talmud.PairedProhibitions
open Catalog

/- SOURCE: Berakhot 22a:10.
MODELING: Keep the two unnamed activities abstract as this unit transmits the comparisons only. Avoid distinguishing homonymous Yehudas. -/

def strictRule (p : Person) (left : Prop) (right : Prop) := p=«rabbi-yohanan-hasandlar» ∧ ¬left ∧ ¬right

def lenient (left : Prop) (right : Prop) := left ∧ right

theorem commonConstraint (left : Prop) (right : Prop) : strictRule «rabbi-yohanan-hasandlar» left right ∨ lenient left right ↔ (left ↔ right) := by
  unfold strictRule lenient at *
  grind

theorem partialLicense (left : Prop) (right : Prop) : left → (¬strictRule «rabbi-yohanan-hasandlar» left right ∧ ¬lenient left right ↔ ¬right) := by
  unfold strictRule lenient at *
  grind

end Talmud.PairedProhibitions
