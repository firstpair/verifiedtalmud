import VerifiedTalmud.Catalog

namespace Talmud.PurchaseQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 6:1:18.
MODELING: Distinguish Lakish's question from the transmitted answer. Heard denotes support for the reported Ashkelon rule, target its proposed extension to Ammon and Moab. Transfer requires an extra premise. -/

def extensionRule (p : Person) (heard : Prop) (target : Prop) (bridge : Prop) := p=«rabbi-shimon-b-lakish» ∧ (bridge → heard → target)

theorem noInferenceWithoutTransfer (heard : Prop) : heard → extensionRule «rabbi-shimon-b-lakish» heard False False ∧ extensionRule «rabbi-shimon-b-lakish» heard True False := by
  unfold extensionRule at *
  grind

theorem missingLink (heard : Prop) (target : Prop) (bridge : Prop) : heard → ¬target → (extensionRule «rabbi-shimon-b-lakish» heard target bridge ↔ ¬bridge) := by
  unfold extensionRule at *
  grind

end Talmud.PurchaseQuestion
