import VerifiedTalmud.Catalog

namespace Talmud.AtypicalPledge
open Catalog

/- SOURCE: Pesachim 53b:2–3.
MODELING: Sheshet’s objection invokes Shimon’s exemption for irregular pledges. Keep applicability of the comparison to the second declaration explicit. -/

def exemption (p : Person) (normal : Prop) (binding : Prop) (comparison : Prop) := p=«shimon-bar-yochai» ∧ (comparison → ¬normal → ¬binding)

def challenge (p : Person) (normal : Prop) (comparison : Prop) := p=«rav-sheshet» ∧ ¬normal ∧ comparison

theorem objectedConsequence (normal : Prop) (binding : Prop) (comparison : Prop) : challenge «rav-sheshet» normal comparison → exemption «shimon-bar-yochai» normal binding comparison → ¬binding := by
  unfold exemption challenge at *
  grind

theorem needAnalogy (normal : Prop) (binding : Prop) (comparison : Prop) : exemption «shimon-bar-yochai» normal binding comparison → binding → ¬normal → ¬comparison := by
  unfold exemption at *
  grind

end Talmud.AtypicalPledge
