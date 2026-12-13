import VerifiedTalmud.CartPayment
import VerifiedTalmud.Catalog

namespace Talmud.EntangledClaim
open Catalog
set_option autoImplicit false

def ownerless (p : Person) (h : Prop) (d y : Nat) := p=«rav-huna» ∧ (h ∧ y=2*d ∨ ¬h ∧ y=0)

theorem noHalf (h : Prop) (d y : Nat) (a : ownerless «rav-huna» h d y) (x : 0<d) : y≠d ∧ (0<y ↔ h) := by
  unfold ownerless at *
  grind

theorem distinguish (h : Prop) (d y z : Nat) (a : ownerless «rav-huna» h d y) (b : CartPayment.pays «rava» False d z) (x : 0<d) : (z<y ↔ h) ∧ (y<z ↔ ¬h) := by
  unfold ownerless at a
  unfold CartPayment.pays at b
  grind

end Talmud.EntangledClaim
