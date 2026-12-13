import VerifiedTalmud.Catalog

namespace Talmud.SeasonalHeadHealth
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:3:6.
MODELING: Represent the two observed states of Rabbi Yohanan, holding other conditions fixed. This does not establish that season alone determines practice or health. -/

def observed (p : Person) (winter : Prop) (healthy : Prop) (arm : Prop) (head : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((winter ∧ healthy ∧ arm ∧ head) ∨ (¬winter ∧ ¬healthy ∧ arm ∧ ¬head))

theorem armAloneAsEvidence (winter : Prop) (healthy : Prop) (arm : Prop) (head : Prop) : observed «rabbi-yochanan-b-napacha» winter healthy arm head → (arm ∧ ¬head ↔ ¬winter ∧ ¬healthy) := by
  unfold observed at *
  grind

theorem headDoesNotIdentifyCause (winter : Prop) (healthy : Prop) (arm : Prop) (head : Prop) : observed «rabbi-yochanan-b-napacha» winter healthy arm head → (head ↔ winter) ∧ (head ↔ healthy) ∧ ¬observed «rabbi-yochanan-b-napacha» False True arm head := by
  unfold observed at *
  grind

end Talmud.SeasonalHeadHealth
