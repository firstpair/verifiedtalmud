import VerifiedTalmud.Catalog

namespace Talmud.GroovedLamp
open Catalog

/- SOURCE: Shabbat 46a:1–3.
MODELING: Yohanan and Lakish are compared on the lamp resembling a jointed object. Both reject actual joints and a large grooved lamp. Lakish permits the smaller grooved case. -/

def groovedLamp (p : Person) (joints : Prop) (grooves : Prop) (large : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (joints ∨ grooves)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (joints ∨ (grooves ∧ large)))

theorem contrast (joints : Prop) (grooves : Prop) (large : Prop) : groovedLamp «rabbi-yochanan-b-napacha» joints grooves large ∧ ¬groovedLamp «rabbi-shimon-b-lakish» joints grooves large ↔ ¬joints ∧ grooves ∧ ¬large := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold groovedLamp; grind

theorem intersection (joints : Prop) (grooves : Prop) (large : Prop) : groovedLamp «rabbi-yochanan-b-napacha» joints grooves large ∧ groovedLamp «rabbi-shimon-b-lakish» joints grooves large ↔ joints ∨ (grooves ∧ large) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold groovedLamp; grind

end Talmud.GroovedLamp
