import VerifiedTalmud.Catalog

namespace Talmud.VesselHundred
open Catalog
set_option autoImplicit false

def split (p : Person) (a b : Nat) := p=«rav-zera» ∧ a+b=100 ∧ a≤60 ∧ b≤60

theorem bound (a b : Nat) (x : split «rav-zera» a b) : 40≤a ∧ 40≤b ∧ (a=60 ↔ b=40) := by
  unfold split at *
  grind

theorem possible (a b : Nat) (x : split «rav-zera» a b) : split «rav-zera» b a ∧ (a=b ↔ a=50) := by
  unfold split at *
  grind

end Talmud.VesselHundred
