import VerifiedTalmud.Catalog

namespace Talmud.SettlementMedium
open Catalog

/- SOURCE: Bava Metzia 63a:5–6.
MODELING: Compare a qualifying produce arrangement with settlement in cash of equal value. Hold eligibility separate from the disputed payment medium. -/

def produce (p : Person) (eligible : Prop) (cash : Prop) := p=rav ∧ eligible ∧ ¬cash

def flexible (p : Person) (eligible : Prop) (cash : Prop) (equalValue : Prop) := p=«rabbi-yannai» ∧ eligible ∧ (¬cash ∨ equalValue)

theorem boundaryOfDispute (eligible : Prop) (cash : Prop) (equalValue : Prop) : ¬(produce rav eligible cash ↔ flexible «rabbi-yannai» eligible cash equalValue) ↔ eligible ∧ cash ∧ equalValue := by
  unfold produce flexible at *
  grind

theorem indifference (eligible : Prop) (equalValue : Prop) : eligible → ((flexible «rabbi-yannai» eligible False equalValue ↔ flexible «rabbi-yannai» eligible True equalValue) ↔ equalValue) := by
  unfold flexible at *
  grind

end Talmud.SettlementMedium
