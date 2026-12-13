import VerifiedTalmud.Catalog

namespace Talmud.CakeYield
open Catalog
set_option autoImplicit false

def orchard (a b c : Nat) := (60≤a+b+c)

theorem balance (a b c : Nat) : orchard a b c ↔ 60-(a+b)≤c := by
  unfold orchard at *
  grind

theorem average (a b c : Nat) (x : orchard a b c) : 20≤a ∨ 20≤b ∨ 20≤c := by
  unfold orchard at *
  grind

end Talmud.CakeYield
