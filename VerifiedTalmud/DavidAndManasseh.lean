import VerifiedTalmud.Catalog

namespace Talmud.DavidAndManasseh
open Catalog

/- SOURCE: Bava Batra 123b:2–3.
MODELING: Test the objection based on David against the reply from Manasseh. Count descent through a participant rather than requiring descent of the named leader. -/

def objection (p : Person) (leader : Prop) (apparent : Prop) := p=«king-david» ∧ apparent ∧ ¬leader

def counter (leader : Prop) (allies : Prop) (apparent : Prop) := apparent ∧ ¬(leader ∨ allies)

theorem forceOfReply (leader : Prop) (allies : Prop) (apparent : Prop) : objection «king-david» leader apparent → (counter leader allies apparent ↔ ¬allies) := by
  unfold objection counter at *
  grind

theorem scopeOfObjection (leader : Prop) (allies : Prop) (apparent : Prop) : counter leader allies apparent → objection «king-david» leader apparent ∧ ¬allies := by
  unfold objection counter at *
  grind

end Talmud.DavidAndManasseh
