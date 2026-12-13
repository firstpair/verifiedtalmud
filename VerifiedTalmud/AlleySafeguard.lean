import VerifiedTalmud.Catalog

namespace Talmud.AlleySafeguard
open Catalog
set_option autoImplicit false

def joint (p : Person) (e m w : Prop) := p=«rabbi-meir» ∧ ((w ∧ e ∧ m) ∨ (¬w ∧ (e ∨ m)))

theorem bread (e m : Prop) : joint «rabbi-meir» e m False ∧ ¬joint «rabbi-meir» e m True ↔ (e ↔ ¬m) := by
  unfold joint at *
  grind

theorem merger (e w : Prop) : joint «rabbi-meir» e True w ↔ (w → e) := by
  unfold joint at *
  grind

end Talmud.AlleySafeguard
