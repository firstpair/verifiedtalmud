import VerifiedTalmud.Catalog

namespace Talmud.IronPalms
open Catalog
set_option autoImplicit false

def reaches (a b c : Nat) := (a<b ∧ b≤a+c)

theorem minimum (a b c : Nat) (x : a<b) : reaches a b c ↔ b-a≤c := by
  unfold reaches at *
  grind

theorem chain (a b c d e : Nat) (x : reaches a b c) (y : reaches b d e) : d≤a+c+e ∧ (d=a+c+e → b=a+c ∧ d=b+e) := by
  unfold reaches at *
  grind

end Talmud.IronPalms
