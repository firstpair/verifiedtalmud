import VerifiedTalmud.Catalog

namespace Talmud.VowReclassification
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 11:1:5.
MODELING: Use Ila’s account of Yose’s objection. Either personal relations or affliction supplies a ground. Exclude independent bars. -/

def yose (p : Person) (affliction : Prop) (personal : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬affliction ∧ personal

def rule (affliction : Prop) (personal : Prop) (dissolvable : Prop) := dissolvable ↔ affliction ∨ personal

theorem continuedEffect (affliction : Prop) (personal : Prop) (dissolvable : Prop) : yose «rabbi-yose-b-chalafta» affliction personal → rule affliction personal dissolvable → dissolvable := by
  unfold yose rule at *
  grind

theorem exclusiveMistake (affliction : Prop) (personal : Prop) (dissolvable : Prop) : rule affliction personal dissolvable → (¬(dissolvable → affliction) ↔ yose «rabbi-yose-b-chalafta» affliction personal) := by
  unfold yose rule at *
  grind

end Talmud.VowReclassification
