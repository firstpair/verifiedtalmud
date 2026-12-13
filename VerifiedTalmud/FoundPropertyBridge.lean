import VerifiedTalmud.Catalog

namespace Talmud.FoundPropertyBridge
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:3:9.
MODELING: Test the closing argument to Zeira. Encode Meir's shared hand for a gift and separately the contested transfer of this rule to a find. No final legal resolution is presumed. -/

def gift (p : Person) (wife : Prop) (husband : Prop) := p=«rabbi-meir» ∧ (wife → husband)

def bridge (wife : Prop) (husband : Prop) (servant : Prop) (master : Prop) := (wife → husband) → (servant → master)

theorem counterexampleIsolatesTheBridge (wife : Prop) (husband : Prop) (servant : Prop) (master : Prop) : gift «rabbi-meir» wife husband → servant → ¬master → ¬bridge wife husband servant master := by
  unfold gift bridge at *
  grind

theorem differentSourceOfControl (wife : Prop) (husband : Prop) (servant : Prop) (master : Prop) : gift «rabbi-meir» wife husband → bridge wife husband servant master → ¬wife → servant → master := by
  unfold gift bridge at *
  grind

end Talmud.FoundPropertyBridge
