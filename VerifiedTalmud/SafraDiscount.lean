import VerifiedTalmud.Catalog

namespace Talmud.SafraDiscount
open Catalog
set_option autoImplicit false

def difference (p : Person) (n : Nat) := if p=«rav-safra» then 100*n-96*n else 0

theorem perCase (n : Nat) : difference «rav-safra» n=4*n := by
  unfold difference at *
  grind

theorem recover (n m : Nat) : difference «rav-safra» n=difference «rav-safra» m ↔ n=m := by
  unfold difference at *
  grind

end Talmud.SafraDiscount
