import VerifiedTalmud.Catalog

namespace Talmud.HyssopTransfer
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:2:4.
MODELING: A denotes the purification offering and B the other purification. Compare the opening permission with the two explicit cross-use restrictions. Leave the wording of the final inference unresolved. -/

def permission (priorA : Prop) (fitB : Prop) := priorA → fitB

def bar (priorA : Prop) (priorB : Prop) (fitA : Prop) (fitB : Prop) := (priorA → ¬fitB) ∧ (priorB → ¬fitA)

theorem decisiveUse (priorA : Prop) (priorB : Prop) (fitA : Prop) (fitB : Prop) : bar priorA priorB fitA fitB → (¬permission priorA fitB ↔ priorA) := by
  unfold permission bar at *
  grind

theorem remainingRestriction (priorA : Prop) (priorB : Prop) (fitA : Prop) (fitB : Prop) : bar priorA priorB fitA fitB ∧ permission priorA fitB ↔ ¬priorA ∧ (priorB → ¬fitA) := by
  unfold permission bar at *
  grind

end Talmud.HyssopTransfer
