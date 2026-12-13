import VerifiedTalmud.Catalog

namespace Talmud.RedemptionHalves
open Catalog
set_option autoImplicit false

def balance (p : Person) (partialCredit : Bool) (a b : Nat) := if p=«abaye» then (if partialCredit then b else 2*b-a) else 0

theorem better (a b : Nat) : balance «abaye» true a b < balance «abaye» false a b ↔ a<b := by
  unfold balance at *
  grind

theorem worse (a b : Nat) (h : 0<b) : balance «abaye» false a b < balance «abaye» true a b ↔ b<a := by
  unfold balance at *
  grind

end Talmud.RedemptionHalves
