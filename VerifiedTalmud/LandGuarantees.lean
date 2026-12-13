import VerifiedTalmud.Catalog

namespace Talmud.LandGuarantees
open Catalog
set_option autoImplicit false

def saved (p : Person) (f g : Prop) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish») ∧ (f ∨ g)

theorem general (f g : Prop) : (saved «rabbi-yochanan-b-napacha» f g ∧ ¬f) ↔ g ∧ ¬f := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold saved at *
  grind

theorem change (f g a b : Prop) (h : saved «rabbi-yochanan-b-napacha» f g) (t : ¬saved «rabbi-shimon-b-lakish» a b) : (f ∧ ¬a) ∨ (g ∧ ¬b) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold saved at *
  grind

end Talmud.LandGuarantees
