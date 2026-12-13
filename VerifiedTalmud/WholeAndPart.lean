import VerifiedTalmud.Catalog

namespace Talmud.WholeAndPart
open Catalog

/- SOURCE: Chullin 89b:11–12.
MODELING: The explanation attributed to Yohanan cites a whole case separate from the olive threshold. Test nonredundancy abstractly, assuming an instance qualifying as a whole. -/

def wholeAndPart (p : Person) (whole : Prop) (size : Nat) (olive : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (whole ∨ olive≤size)

theorem criterion (whole : Prop) (size : Nat) (olive : Nat) : wholeAndPart «rabbi-yochanan-b-napacha» whole size olive ∧ size<olive ↔ whole ∧ size<olive := by
  unfold wholeAndPart at *
  grind

theorem consequence (whole : Prop) (size : Nat) (olive : Nat) : wholeAndPart «rabbi-yochanan-b-napacha» whole size olive ∧ ¬wholeAndPart «rabbi-yochanan-b-napacha» whole size (olive+1) ↔ ¬whole ∧ size=olive := by
  unfold wholeAndPart at *
  grind

end Talmud.WholeAndPart
