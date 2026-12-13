import VerifiedTalmud.Catalog

namespace Talmud.RivalPresidencies
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 2:2:5.
MODELING: Judah ben Tabbai and Shimon ben Shetah exchange offices in the two transmissions. Presidency is binary among them. Evidence designates taking the Alexandria invitation as decisive, a stronger premise than textual support. -/

def first (p : Person) (judah : Prop) (simeon : Prop) := p=«yehudah-b-tabbai» ∧ judah ∧ ¬simeon

def reverse (p : Person) (judah : Prop) (simeon : Prop) := p=«shimon-b-shetach» ∧ simeon ∧ ¬judah

def support (judah : Prop) (evidence : Prop) := evidence → judah

theorem alternativesExcludeCopresidency (judah : Prop) (simeon : Prop) : first «yehudah-b-tabbai» judah simeon ∨ reverse «shimon-b-shetach» judah simeon → (judah ↔ ¬simeon) := by
  unfold first reverse at *
  grind

theorem evidentialCostOfReversal (judah : Prop) (simeon : Prop) (evidence : Prop) : first «yehudah-b-tabbai» judah simeon ∨ reverse «shimon-b-shetach» judah simeon → support judah evidence → evidence → first «yehudah-b-tabbai» judah simeon ∧ ¬reverse «shimon-b-shetach» judah simeon := by
  unfold first reverse support at *
  grind

end Talmud.RivalPresidencies
