import VerifiedTalmud.Catalog

namespace Talmud.DayAmbiguity
open Catalog
set_option autoImplicit false

def due (p : Person) (complete identified : Prop) :=
  complete ∧ (identified ∨ p = «rabbi-eliezer-b-hyrcanus»)

theorem gap (c i : Prop) : (due «rabbi-eliezer-b-hyrcanus» c i ∧ ¬due «rabbi-yehoshua-b-hananyah» c i) ↔ c ∧ ¬i := by
  have h : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold due
  grind

theorem agreement (c i : Prop) : (due «rabbi-eliezer-b-hyrcanus» c i ↔ due «rabbi-yehoshua-b-hananyah» c i) ↔ (c → i) := by
  have h : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold due
  grind

end Talmud.DayAmbiguity
