import VerifiedTalmud.Catalog

namespace Talmud.WalledSale
open Catalog
set_option autoImplicit false

def openWindow (p : Person) (days : Nat) :=
  p = «rabi» ∧ 2 ≤ days ∧ days < 365

theorem resale (a b : Nat) :
    openWindow «rabi» (a+b) ↔ 2-a ≤ b ∧ b < 365-a := by
  unfold openWindow at *
  grind

theorem contrast (d : Nat) :
    (openWindow «rabi» d ∧ ¬(d < 354)) ↔ 354 ≤ d ∧ d < 365 := by
  unfold openWindow at *
  grind

end Talmud.WalledSale
