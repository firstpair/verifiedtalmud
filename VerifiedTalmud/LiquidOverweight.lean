import VerifiedTalmud.Catalog

namespace Talmud.LiquidOverweight
open Catalog
set_option autoImplicit false

def extra (p : Person) (n q t : Nat) := p=«rav» ∧ (n=10*q ∧ t=q)

theorem ratio (n q t : Nat) (x : extra «rav» n q t) : 100*t=10*n ∧ (0<n → t<n) := by
  unfold extra at *
  grind

theorem combine (n q t a b c : Nat) (x : extra «rav» n q t) (y : extra «rav» a b c) : extra «rav» (n+a) (q+b) (t+c) ∧ (n<a ↔ t<c) := by
  unfold extra at *
  grind

end Talmud.LiquidOverweight
