import VerifiedTalmud.Catalog

namespace Talmud.CharityChallenge
open Catalog
set_option autoImplicit false

def grounds (p : Person) (g d : Prop) := (p=«rabbi-eliezer-b-hyrcanus» ∧ g) ∨ (p=«rabbi-yehoshua-b-hananyah» ∧ d)

theorem separate (g d : Prop) : (grounds «rabbi-eliezer-b-hyrcanus» g d ∧ ¬ grounds «rabbi-yehoshua-b-hananyah» g d) ↔ g ∧ ¬d := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold grounds at *
  grind

theorem overlap (g d : Prop) : (grounds «rabbi-eliezer-b-hyrcanus» g d ∧ grounds «rabbi-yehoshua-b-hananyah» g d) ↔ g ∧ d := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold grounds at *
  grind

end Talmud.CharityChallenge
