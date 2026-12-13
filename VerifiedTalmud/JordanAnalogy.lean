import VerifiedTalmud.Catalog

namespace Talmud.JordanAnalogy
open Catalog

/- SOURCE: Bekhorot 55a:14.
MODELING: Shimon’s inference about Canaan rests on treating the paired places alike. Model only that geographic classification. -/

def reading (p : Person) (jericho : Prop) (jordan : Prop) (parallel : Prop) := p=«shimon-bar-yochai» ∧ (parallel → (jericho ↔ jordan))

theorem transferConclusion (jericho : Prop) (jordan : Prop) (parallel : Prop) : reading «shimon-bar-yochai» jericho jordan parallel → jericho → parallel → jordan := by
  unfold reading at *
  grind

theorem priceOfExclusion (jericho : Prop) (jordan : Prop) (parallel : Prop) : jericho → ¬jordan → (reading «shimon-bar-yochai» jericho jordan parallel ↔ ¬parallel) := by
  unfold reading at *
  grind

end Talmud.JordanAnalogy
