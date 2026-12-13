import VerifiedTalmud.Catalog

namespace Talmud.PebbleVariant
open Catalog
set_option autoImplicit false

def variant (p : Person) (e f g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((e → f) ∧ (¬e → g))

theorem disputed (e f g : Prop) (h : variant «rabbi-yochanan-b-napacha» e f g) (x : ¬(f ↔ g)) : (e ↔ f) ∧ (¬e ↔ g) := by
  unfold variant at *
  grind

theorem split (f g : Prop) : (variant «rabbi-yochanan-b-napacha» True f g ∧ variant «rabbi-yochanan-b-napacha» False f g) ↔ f ∧ g := by
  unfold variant at *
  grind

end Talmud.PebbleVariant
