import VerifiedTalmud.Catalog

namespace Talmud.CisternSafety
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 2:1:14.
MODELING: Separate the ordinary breakage and spillage condition from Shimon's inclusion of impurity. Assume the impurity in question is relevant to the ruling. -/

def ordinary (broken : Prop) (spilled : Prop) := ¬broken ∧ ¬spilled

def strict (p : Person) (broken : Prop) (spilled : Prop) (impure : Prop) := p=«shimon-bar-yochai» ∧ ¬broken ∧ ¬spilled ∧ ¬impure

theorem distinctCondition (broken : Prop) (spilled : Prop) (impure : Prop) : ordinary broken spilled ∧ ¬strict «shimon-bar-yochai» broken spilled impure ↔ ¬broken ∧ ¬spilled ∧ impure := by
  unfold ordinary strict at *
  grind

theorem whenPurificationCannotRepair (broken : Prop) (spilled : Prop) : ¬strict «shimon-bar-yochai» broken spilled False ↔ broken ∨ spilled := by
  unfold strict at *
  grind

end Talmud.CisternSafety
