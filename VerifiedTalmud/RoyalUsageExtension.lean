import VerifiedTalmud.Catalog

namespace Talmud.RoyalUsageExtension
open Catalog

/- SOURCE: Shabbat 128a:9.
MODELING: Within the example compare ordinary princely custom with Shimon's extension to all Israel. Wider class denotes membership in that extension. This models the appeal to social practice only. -/

def prior (customary : Prop) (royal : Prop) := customary ∧ royal

def expanded (p : Person) (customary : Prop) (royal : Prop) (widerClass : Prop) := p=«shimon-bar-yochai» ∧ customary ∧ (royal ∨ widerClass)

theorem addedUsers (customary : Prop) (royal : Prop) (widerClass : Prop) : expanded «shimon-bar-yochai» customary royal widerClass ∧ ¬prior customary royal ↔ customary ∧ widerClass ∧ ¬royal := by
  unfold prior expanded at *
  grind

theorem noReverseInference (customary : Prop) (royal : Prop) (widerClass : Prop) : expanded «shimon-bar-yochai» customary royal widerClass → widerClass → expanded «shimon-bar-yochai» customary True widerClass ∧ expanded «shimon-bar-yochai» customary False widerClass := by
  unfold expanded at *
  grind

end Talmud.RoyalUsageExtension
