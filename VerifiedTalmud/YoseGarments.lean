import VerifiedTalmud.Catalog

namespace Talmud.YoseGarments
open Catalog
set_option autoImplicit false

def capacity (p : Person) (trips : Nat) :=
  if p = «rabbi-yose-b-chalafta» then 18*trips else 0

theorem least (n k : Nat) :
    n ≤ capacity «rabbi-yose-b-chalafta» k ↔ (n+17)/18 ≤ k := by
  simp [capacity]
  omega

def inventory (paired single last : Nat) := 2*paired+single+last

theorem final_group (n : Nat) :
    inventory 4 9 n = capacity «rabbi-yose-b-chalafta» 1 ↔ n = 1 := by
  simp [inventory,capacity]
  omega

end Talmud.YoseGarments
