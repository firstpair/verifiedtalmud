import VerifiedTalmud.Catalog

namespace Talmud.StandingForValuation
open Catalog

/- SOURCE: Temurah 33b:12–14.
MODELING: Compare the alternatives for Rav's reading of the Rabbis, with only altar and maintenance cases considered in the respective scope. Passing a standing test is distinct from establishing full redeemability. -/

def lakish (p : Person) (maintenance : Prop) (canStand : Prop) := p=«rabbi-shimon-b-lakish» ∧ (maintenance → canStand)

def yohanan (p : Person) (canStand : Prop) := p=«rabbi-yochanan-b-napacha» ∧ canStand

theorem separatingCase (maintenance : Prop) (canStand : Prop) : lakish «rabbi-shimon-b-lakish» maintenance canStand ∧ ¬yohanan «rabbi-yochanan-b-napacha» canStand ↔ ¬maintenance ∧ ¬canStand := by
  unfold lakish yohanan at *
  grind

theorem diagnosticClassification (maintenance : Prop) (canStand : Prop) : ¬canStand → ((lakish «rabbi-shimon-b-lakish» maintenance canStand ↔ yohanan «rabbi-yochanan-b-napacha» canStand) ↔ maintenance) := by
  unfold lakish yohanan at *
  grind

end Talmud.StandingForValuation
