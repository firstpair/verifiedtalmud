import VerifiedTalmud.Catalog

namespace Talmud.AdjacentDays
open Catalog
set_option autoImplicit false

def crosses (p : Person) (fromSabbath : Prop) :=
  p = «rabbi-yishmael-b-elisha» ∧ fromSabbath

theorem distinguishes (s : Prop) :
    (crosses «rabbi-yishmael-b-elisha» s ↔ crosses «rabbi-akiva» s) ↔ ¬s := by
  have h : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold crosses
  grind

theorem asymmetry (s : Prop) :
    (crosses «rabbi-yishmael-b-elisha» s ↔ ¬crosses «rabbi-yishmael-b-elisha» (¬s)) ∧
    ¬(crosses «rabbi-akiva» s ∨ crosses «rabbi-akiva» (¬s)) := by
  have h : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold crosses
  grind

end Talmud.AdjacentDays
