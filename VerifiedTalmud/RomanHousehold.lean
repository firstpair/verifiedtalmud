import VerifiedTalmud.Catalog

namespace Talmud.RomanHousehold
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:13:4.
MODELING: Represent the observation made by the delegation including Rabbi Yehoshua and two candidate explanations for the detour. Test explanatory sufficiency without claiming that the observation establishes the suspicion. -/

def observation (p : Person) (served : Prop) (room : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (served → room)

def alternatives (room : Prop) (idols : Prop) (father : Prop) := room ↔ idols ∨ father

theorem additionalPremise (served : Prop) (room : Prop) (idols : Prop) (father : Prop) : observation «rabbi-yehoshua-b-hananyah» served room → served → alternatives room idols father → (idols ↔ (father → idols)) := by
  unfold observation alternatives at *
  grind

theorem alternativeAccount (served : Prop) (room : Prop) (idols : Prop) (father : Prop) : alternatives room idols father → father → ¬idols → room ∧ observation «rabbi-yehoshua-b-hananyah» served room := by
  unfold observation alternatives at *
  grind

end Talmud.RomanHousehold
