import VerifiedTalmud.Catalog

namespace Talmud.MerchantError
open Catalog
set_option autoImplicit false

def tolerated (p : Person) (e v : Nat) := p=«rav-zera» ∧ (6*e≤v)

theorem maximum (e v : Nat) : (tolerated «rav-zera» e v ∧ ¬tolerated «rav-zera» (e+1) v) ↔ e=v/6 := by
  unfold tolerated at *
  grind

theorem combine (e v f w : Nat) (x : tolerated «rav-zera» e v) (y : tolerated «rav-zera» f w) : tolerated «rav-zera» (e+f) (v+w) ∧ (6*(e+f)=v+w ↔ 6*e=v ∧ 6*f=w) := by
  unfold tolerated at *
  grind

end Talmud.MerchantError
