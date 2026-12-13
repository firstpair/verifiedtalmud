import VerifiedTalmud.Catalog

namespace Talmud.DividedFestival
open Catalog
set_option autoImplicit false

def split (p : Person) (a b : Nat) := p=«rav» ∧ a=b ∧ 0<a

theorem even (a b : Nat) (h : split «rav» a b) : a+b=a+a ∧ 1≤b := by
  unfold split at *
  grind

theorem add (a b u v : Nat) (h : split «rav» a b) : split «rav» (a+u) (b+v) ↔ u=v := by
  unfold split at *
  grind

end Talmud.DividedFestival
