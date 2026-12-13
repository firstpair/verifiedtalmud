import VerifiedTalmud.Catalog

namespace Talmud.ArkAnalogy
open Catalog
set_option autoImplicit false

def restriction (p : Person) (a f x : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a ∨ f) ∧ x)

theorem festival (f x : Prop) : (restriction «rabbi-yochanan-b-napacha» False f x ∧ ¬ restriction «rabbi-yochanan-b-napacha» False False x) ↔ f ∧ x := by
  unfold restriction at *
  grind

theorem tithe (a x : Prop) : (¬ restriction «rabbi-yochanan-b-napacha» a False x ∧ restriction «rabbi-yochanan-b-napacha» a True x) ↔ ¬a ∧ x := by
  unfold restriction at *
  grind

end Talmud.ArkAnalogy
