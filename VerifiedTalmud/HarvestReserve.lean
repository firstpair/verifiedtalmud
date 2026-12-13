import VerifiedTalmud.Catalog

namespace Talmud.HarvestReserve
open Catalog
set_option autoImplicit false

def reserve (a b c : Nat) := (a+1=b ∧ b+1=c)

theorem window (a b c : Nat) (x : reserve a b c) : c-a=2 ∧ a+c=2*b ∧ a<b := by
  unfold reserve at *
  grind

theorem cycles (a b c d e f : Nat) (x : reserve a b c) (y : reserve d e f) (q : e=b+7) : d-c=5 ∧ c<d ∧ f-a=9 := by
  unfold reserve at *
  grind

end Talmud.HarvestReserve
