import VerifiedTalmud.ContactWine
import VerifiedTalmud.Catalog

namespace Talmud.CartPayment
open Catalog
set_option autoImplicit false

def pays (p : Person) (z : Prop) (d y : Nat) := p=«rava» ∧ ((z ∧ y=2*d) ∨ (¬z ∧ y=d))

theorem recover (z : Prop) (d y : Nat) (a : pays «rava» z d y) (h : 0<d) : (y=2*d ↔ z) ∧ (y=d ↔ ¬z) := by
  unfold pays at *
  grind

theorem parallel (z w : Prop) (d y : Nat) (a : pays «rava» z d y) (b : ContactWine.follows «rav-ashi» z w) (h : 0<d) : w ↔ d<y := by
  unfold pays at a
  unfold ContactWine.follows at b
  grind

end Talmud.CartPayment
