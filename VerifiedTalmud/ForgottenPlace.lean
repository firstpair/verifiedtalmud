import VerifiedTalmud.Catalog

namespace Talmud.ForgottenPlace
open Catalog
set_option autoImplicit false

def grounds (p : Person) (impurity place : Prop) :=
  impurity ∨ (p = «rabbi-yishmael-b-elisha» ∧ place)

theorem discrepancy (u s : Prop) :
    grounds «rabbi-yishmael-b-elisha» u s ∧ ¬grounds «rabbi-akiva» u s ↔ s ∧ ¬u := by
  simp [grounds,show «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» by decide]
  grind

theorem distinguish (u s t : Prop) :
    ¬(grounds «rabbi-yishmael-b-elisha» u s ↔ grounds «rabbi-yishmael-b-elisha» u t)
    ↔ ¬u ∧ ¬(s ↔ t) := by
  unfold grounds
  grind

end Talmud.ForgottenPlace
