import VerifiedTalmud.Catalog

namespace Talmud.NearestFunds
open Catalog
set_option autoImplicit false

def closer (a b : Nat) := (a<b)

theorem middle (a b : Nat) : (¬ closer a b ∧ ¬ closer b a) ↔ a=b := by
  unfold closer at *
  grind

theorem movement (a b k : Nat) (x : closer a b) (h : k≤b) : (closer (a+k) (b-k) ↔ 2*k<b-a) ∧ (a+k=b-k ↔ 2*k=b-a) := by
  unfold closer at *
  grind

end Talmud.NearestFunds
