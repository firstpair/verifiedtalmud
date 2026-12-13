import VerifiedTalmud.Catalog

namespace Talmud.VisibleRent
open Catalog

/- SOURCE: Moed Katan 22b:14–15.
MODELING: Hold the other conditions of mourning fixed. Distinguish the basic tear from cutting through the hem. Compare the optional and mandatory hem rules with Rabbi Yehuda's insistence on a visible separation. -/

def firstView (parent : Prop) (hem : Prop) (tear : Prop) := tear ∧ (parent → hem)

def separate (p : Person) (hem : Prop) (tear : Prop) := p=«rabbi-yehudah-b-ilai» ∧ tear ∧ hem

theorem limitedDisagreement (parent : Prop) (hem : Prop) (tear : Prop) : firstView parent hem tear ∧ ¬separate «rabbi-yehudah-b-ilai» hem tear ↔ tear ∧ ¬parent ∧ ¬hem := by
  unfold firstView separate at *
  grind

theorem parentTest (hem : Prop) (tear : Prop) : separate «rabbi-yehudah-b-ilai» hem tear ↔ firstView True hem tear ∧ firstView False hem tear := by
  unfold firstView separate at *
  grind

end Talmud.VisibleRent
