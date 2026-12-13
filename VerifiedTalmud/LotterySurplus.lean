import VerifiedTalmud.Catalog

namespace Talmud.LotterySurplus
open Catalog
set_option autoImplicit false

def extrasForSale (p : Person) (afterLot : Nat) :=
  if p = «rabbi-yehudah-b-ilai» then 0 else afterLot
def purchases (before afterLot : Nat) := before + 2 * afterLot

theorem account (b a : Nat) (q : Person) (first : q ≠ «rabbi-yehudah-b-ilai») :
    purchases b a = (b+a) + (extrasForSale q a - extrasForSale «rabbi-yehudah-b-ilai» a) := by
  unfold extrasForSale purchases at *
  grind

theorem recover (b a n : Nat) (cases : b+a=n) (q : Person) (first : q ≠ «rabbi-yehudah-b-ilai») :
    purchases b a - n = extrasForSale q a ∧ 2*n - purchases b a = b := by
  unfold extrasForSale purchases at *
  grind

end Talmud.LotterySurplus
