import VerifiedTalmud.Catalog

namespace Talmud.SinaiTransition
open Catalog

/- SOURCE: Taanit 21b:4.
MODELING: In Yose's analogy hold the place fixed. Earlier and later denote the same restriction being in force with the Presence and after withdrawal. -/

def sinai (p : Person) (earlier : Prop) (later : Prop) := p=«rabbi-yose-b-chalafta» ∧ earlier ∧ ¬later

def fixed (earlier : Prop) (later : Prop) := earlier ↔ later

theorem locationInsufficient (earlier : Prop) (later : Prop) : sinai «rabbi-yose-b-chalafta» earlier later → ¬fixed earlier later := by
  unfold sinai fixed at *
  grind

theorem whichDependencyWorks (f : Prop → Prop) (earlier later : Prop) : sinai «rabbi-yose-b-chalafta» earlier later → (f True ↔ earlier) → (f False ↔ later) → ∀ x : Prop, f x ↔ x := by
  unfold sinai
  intro h a b x
  by_cases hx : x
  · have hxt : x = True := propext (by grind)
    rw [hxt]
    grind
  · have hxf : x = False := propext (by grind)
    rw [hxf]
    grind

end Talmud.SinaiTransition
