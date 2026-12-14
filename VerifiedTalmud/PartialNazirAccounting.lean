import VerifiedTalmud.Catalog

namespace Talmud.PartialNazirAccounting
open Catalog

/- SOURCE: Nedarim 83a:5–6.
MODELING: Distinguish a regular duty for partial observance from a separate explanation based on doubt. Assume no ordinary three and only these proposed grounds for the bird. -/

def reply (partialDuty : Prop) (three : Prop) (bird : Prop) (doubt : Prop) := (partialDuty → three) ∧ (bird → partialDuty ∨ doubt)

def report (three : Prop) (bird : Prop) := bird ∧ ¬three

theorem whatTheBirdImplies (partialDuty : Prop) (three : Prop) (bird : Prop) (doubt : Prop) : reply partialDuty three bird doubt → report three bird → doubt ∧ ¬partialDuty := by
  unfold reply report at *
  grind

theorem whyTheObjectionAppears (partialDuty : Prop) (three : Prop) (bird : Prop) (doubt : Prop) : reply partialDuty three bird doubt → bird → ¬doubt → three := by
  unfold reply at *
  grind

end Talmud.PartialNazirAccounting
