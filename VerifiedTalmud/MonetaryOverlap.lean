import VerifiedTalmud.Catalog

namespace Talmud.MonetaryOverlap
open Catalog
set_option autoImplicit false

def liable (p : Person) (c : Prop) := ¬c ∧ p=«rabbi-yochanan-b-napacha»

theorem gap (c : Prop) : (liable «rabbi-yochanan-b-napacha» c ∧ ¬liable «rabbi-shimon-b-lakish» c) ↔ ¬c := by
  have dist : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold liable at *
  grind

theorem agreement (c : Prop) : (liable «rabbi-yochanan-b-napacha» c ↔ liable «rabbi-shimon-b-lakish» c) ↔ c := by
  have dist : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold liable at *
  grind

end Talmud.MonetaryOverlap
