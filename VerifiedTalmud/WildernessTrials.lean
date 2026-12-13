import VerifiedTalmud.Catalog

namespace Talmud.WildernessTrials
open Catalog
set_option autoImplicit false

def totals (p : Person) (pairs singles : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ pairs + singles = 6 ∧ 2*pairs + singles = 10

theorem reconstruct (a b : Nat) : totals «rabbi-yehudah-b-ilai» a b ↔ a=4 ∧ b=2 := by
  unfold totals at *
  grind

theorem missing (pairs singles remain : Nat) (h : totals «rabbi-yehudah-b-ilai» pairs singles)
    : 2*remain + singles = 8 ↔ remain+1=pairs := by
  unfold totals at *
  grind

end Talmud.WildernessTrials
