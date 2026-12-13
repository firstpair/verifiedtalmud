import VerifiedTalmud.Catalog

namespace Talmud.WesternPairReport
open Catalog

/- SOURCE: Berakhot 45b:8–10.
MODELING: Zeira reads Yohanan as excluding a pair's invitation. Huna offers Rav as an alternative source of the permissive report. Assume the report is accurate and comes from one of those two. -/

def reading (p : Person) (permitted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬permitted

def origins (p : Person) (fromRav : Prop) (fromYohanan : Prop) (permitted : Prop) := p=«rav-huna» ∧ (fromRav ∨ fromYohanan) ∧ (fromYohanan → permitted)

theorem reconciliation (fromRav : Prop) (fromYohanan : Prop) (permitted : Prop) : reading «rabbi-yochanan-b-napacha» permitted → (origins «rav-huna» fromRav fromYohanan permitted ↔ fromRav ∧ ¬fromYohanan) := by
  unfold reading origins at *
  grind

theorem ifTheAlternativeIsRemoved (fromRav : Prop) (fromYohanan : Prop) (permitted : Prop) : origins «rav-huna» fromRav fromYohanan permitted → ¬fromRav → ¬reading «rabbi-yochanan-b-napacha» permitted := by
  unfold reading origins at *
  grind

end Talmud.WesternPairReport
