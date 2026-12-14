import VerifiedTalmud.Catalog

namespace Talmud.DonatedLampMemory
open Catalog
set_option autoImplicit false

def change (p : Person) (g f m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((m ↔ ¬g ∨ f))

theorem difference (g a b : Prop) (x : change «rabbi-yochanan-b-napacha» g False a) (y : change «rabbi-yochanan-b-napacha» g True b) : (a≠b ↔ g) ∧ b := by
  unfold change at *
  grind

theorem infer (g f m : Prop) (x : change «rabbi-yochanan-b-napacha» g f m) (k : ¬m) : g ∧ ¬f := by
  unfold change at *
  grind

end Talmud.DonatedLampMemory
