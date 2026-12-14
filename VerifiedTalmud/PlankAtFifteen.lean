import VerifiedTalmud.Catalog

namespace Talmud.PlankAtFifteen
open Catalog
set_option autoImplicit false

def opening (p : Person) (u w e g : Nat) := p=«rav» ∧ (0<u ∧ w≤15*u ∧ 0<e ∧ 2*u+3*u+e+g=w)

theorem clearance (u w e g : Nat) (x : opening «rav» u w e g) : g<10*u ∧ 2*u<3*u+e := by
  unfold opening at *
  grind

theorem exact (u w e g : Nat) (x : opening «rav» u w e g) : 10*u-g=e+(15*u-w) := by
  unfold opening at *
  grind

end Talmud.PlankAtFifteen
