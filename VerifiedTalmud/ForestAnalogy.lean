import VerifiedTalmud.Catalog

namespace Talmud.ForestAnalogy
open Catalog

/- SOURCE: Makkot 7b:7.
MODELING: The forest analogy requires both parties to have entry rights. Compare a public-place-only rule under the assumption that public places in the model admit both. -/

def forest (firstMayEnter : Prop) (secondMayEnter : Prop) := firstMayEnter ∧ secondMayEnter

def publicTest (publicPlace : Prop) := publicPlace

theorem privateAccess (firstMayEnter : Prop) (secondMayEnter : Prop) (publicPlace : Prop) : (publicPlace → firstMayEnter ∧ secondMayEnter) → (¬(forest firstMayEnter secondMayEnter ↔ publicTest publicPlace) ↔ ¬publicPlace ∧ firstMayEnter ∧ secondMayEnter) := by
  unfold forest publicTest at *
  grind

theorem onePartyInsufficient (firstMayEnter : Prop) (secondMayEnter : Prop) : firstMayEnter → (¬forest firstMayEnter secondMayEnter ↔ ¬secondMayEnter) := by
  unfold forest at *
  grind

end Talmud.ForestAnalogy
