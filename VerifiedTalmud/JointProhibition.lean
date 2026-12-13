import VerifiedTalmud.Catalog

namespace Talmud.JointProhibition
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 4:5:2.
MODELING: Separate Simeon’s ownership bar on direct action from combining adjacent properties to affect the middle ground. Direct means acting upon the neighbor’s property. -/

def bar (p : Person) (direct : Prop) := p=«shimon-bar-yochai» ∧ ¬direct

def combination (own : Prop) (neighbor : Prop) (combined : Prop) := combined ↔ own ∧ neighbor

theorem conjunction (own : Prop) (neighbor : Prop) (combined : Prop) (direct : Prop) : bar «shimon-bar-yochai» direct ∧ combination own neighbor combined ∧ combined ↔ own ∧ neighbor ∧ combined ∧ ¬direct := by
  unfold bar combination at *
  grind

theorem mistakenImplication (own : Prop) (neighbor : Prop) (combined : Prop) (direct : Prop) : bar «shimon-bar-yochai» direct → combination own neighbor combined → own → neighbor → ¬(combined → direct) := by
  unfold bar combination at *
  grind

end Talmud.JointProhibition
