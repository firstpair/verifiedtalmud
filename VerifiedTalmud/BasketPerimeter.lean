import VerifiedTalmud.Catalog

namespace Talmud.BasketPerimeter
open Catalog

/- SOURCE: Eruvin 33b:6–7.
MODELING: Use Yose’s case with an enclosing basket as a sufficient condition only. Other denotes any independently sufficient ground. Compare the objection’s outcome without generalizing basket width. -/

def test (p : Person) (encircled : Prop) (privateArea : Prop) := p=«rabbi-yose-b-yehudah» ∧ (encircled → privateArea)

def independent (other : Prop) (privateArea : Prop) := other → privateArea

theorem negativeEvidence (encircled : Prop) (other : Prop) (privateArea : Prop) : test «rabbi-yose-b-yehudah» encircled privateArea → independent other privateArea → ¬privateArea → ¬encircled ∧ ¬other := by
  unfold test independent at *
  grind

theorem distinctionOnlyPermits (encircled : Prop) : ¬encircled → test «rabbi-yose-b-yehudah» encircled True ∧ test «rabbi-yose-b-yehudah» encircled False := by
  unfold test at *
  grind

end Talmud.BasketPerimeter
