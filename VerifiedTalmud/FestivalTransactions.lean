import VerifiedTalmud.Catalog

namespace Talmud.FestivalTransactions
open Catalog

/- SOURCE: Avodah Zarah 6b:3–4.
MODELING: Compare readings of the post-transaction restriction for the festival and its preceding period in the two versions of the exchange. -/

def extended (p : Person) (festival : Prop) (prior : Prop) (restricted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (restricted ↔ festival ∨ prior)

def exactDay (p : Person) (festival : Prop) (restricted : Prop) := p=«rabbi-shimon-b-lakish» ∧ (restricted ↔ festival)

theorem disputedPeriod (festival : Prop) (prior : Prop) (restricted : Prop) : ¬(extended «rabbi-yochanan-b-napacha» festival prior restricted ↔ exactDay «rabbi-shimon-b-lakish» festival restricted) ↔ prior ∧ ¬festival := by
  unfold extended exactDay at *
  grind

theorem commonRestriction (festival : Prop) (prior : Prop) (restricted : Prop) : restricted → (extended «rabbi-yochanan-b-napacha» festival prior restricted ∧ exactDay «rabbi-shimon-b-lakish» festival restricted ↔ festival) := by
  unfold extended exactDay at *
  grind

end Talmud.FestivalTransactions
