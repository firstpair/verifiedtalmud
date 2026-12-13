import VerifiedTalmud.Catalog

namespace Talmud.CourtOfferingExchange
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 1:1:9.
MODELING: Follow the allocations in this Jerusalem witness as printed. Whole and partial rulings are treated as the two possible explanations for an observed allocation, without importing rules from elsewhere. -/

def allocation (p : Person) (whole : Prop) (partialCase : Prop) (court : Prop) (individual : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (whole → court ∧ ¬individual) ∧ (partialCase → ¬court ∧ individual)

theorem noSimultaneousTriggers (whole : Prop) (partialCase : Prop) (court : Prop) (individual : Prop) : allocation «rabbi-yochanan-b-napacha» whole partialCase court individual → ¬(whole ∧ partialCase) := by
  unfold allocation at *
  grind

theorem identifyTheRuling (whole : Prop) (partialCase : Prop) (court : Prop) (individual : Prop) : allocation «rabbi-yochanan-b-napacha» whole partialCase court individual → whole ∨ partialCase → (court ↔ whole) ∧ (individual ↔ partialCase) ∧ ¬(court ↔ individual) := by
  unfold allocation at *
  grind

end Talmud.CourtOfferingExchange
