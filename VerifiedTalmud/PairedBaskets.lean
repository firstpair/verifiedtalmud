import VerifiedTalmud.Catalog

namespace Talmud.PairedBaskets
open Catalog
set_option autoImplicit false

def spice (p : Person) (o a b : Nat) := p=«rav-dimi» ∧ (0<o ∧ o≤a ∧ o≤a+b)

theorem dispute (o a b : Nat) (x : 0<o) : (o≤a+b ∧ ¬spice «rav-dimi» o a b) ↔ a<o ∧ o-a≤b := by
  unfold spice at *
  grind

theorem replacement (o a b k : Nat) (x : spice «rav-dimi» o a b) (y : k≤a) : spice «rav-dimi» o (a-k) (b+k) ↔ k≤a-o := by
  unfold spice at *
  grind

end Talmud.PairedBaskets
