import VerifiedTalmud.Catalog

namespace Talmud.HiddenGrave
open Catalog
set_option autoImplicit false

def visible (p : Person) (h i : Prop) := (p=«rabbi-yaakov-b-acha» ∨ p=«rabbi-yochanan-b-napacha») ∧ (i → ¬h)

theorem joint (h i : Prop) (x : visible «rabbi-yochanan-b-napacha» h i) : visible «rabbi-yaakov-b-acha» h i ∧ (h → ¬i) := by
  have distinct : «rabbi-yaakov-b-acha» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold visible at *
  grind

theorem converse (h : Prop) : visible «rabbi-yochanan-b-napacha» h True ∧ visible «rabbi-yaakov-b-acha» h False ↔ ¬h := by
  have distinct : «rabbi-yaakov-b-acha» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold visible at *
  grind

end Talmud.HiddenGrave
