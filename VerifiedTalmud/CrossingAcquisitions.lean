import VerifiedTalmud.Catalog

namespace Talmud.CrossingAcquisitions
open Catalog
set_option autoImplicit false

def acquire (p : Person) (g f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬f → g) ∨ p=«rabbi-shimon-b-lakish» ∧ (¬g → f)

theorem equivalence (g f : Prop) : (acquire «rabbi-yochanan-b-napacha» g f ↔ acquire «rabbi-shimon-b-lakish» g f) ∧ (acquire «rabbi-yochanan-b-napacha» g f ↔ g ∨ f) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold acquire at *
  grind

theorem direction (g : Prop) : (acquire «rabbi-yochanan-b-napacha» g False ∧ acquire «rabbi-shimon-b-lakish» g True) ↔ g := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold acquire at *
  grind

end Talmud.CrossingAcquisitions
