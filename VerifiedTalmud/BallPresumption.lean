import VerifiedTalmud.Catalog

namespace Talmud.BallPresumption
open Catalog
set_option autoImplicit false

def challenge (p : Person) (d : Nat) (w : Prop) := p=«ravina-(i)» ∧ ((4<d ∧ ¬w) ∨ (d<4 ∧ w))

theorem cross (a b : Nat) (x : a<4) (y : 4<b) (w : Prop) : challenge «ravina-(i)» a w ↔ ¬challenge «ravina-(i)» b w := by
  unfold challenge at *
  grind

theorem mismatch (d : Nat) (w : Prop) (x : challenge «ravina-(i)» d w) : d≠4 ∧ (w ↔ d<4) := by
  unfold challenge at *
  grind

end Talmud.BallPresumption
