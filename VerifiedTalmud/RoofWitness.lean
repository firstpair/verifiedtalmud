import VerifiedTalmud.Catalog

namespace Talmud.RoofWitness
open Catalog
set_option autoImplicit false

def objection (p : Person) (h : Nat) (g o : Prop) := p=«rabbi-oshaya» ∧ ((g ∧ 4<h → o))

theorem high (h : Nat) (g o : Prop) (x : objection «rabbi-oshaya» h g o) (q : 4<h) (r : ¬o) : ¬g ∧ ¬objection «rabbi-oshaya» (h+1) True o := by
  unfold objection at *
  grind

theorem sensitivity (h : Nat) (g : Prop) : (objection «rabbi-oshaya» h g False ∧ ¬objection «rabbi-oshaya» (h+1) g False) ↔ h=4 ∧ g := by
  unfold objection at *
  grind

end Talmud.RoofWitness
