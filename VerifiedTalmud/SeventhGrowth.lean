import VerifiedTalmud.Catalog

namespace Talmud.SeventhGrowth
open Catalog
set_option autoImplicit false

def reached (p : Person) (grown final : Nat) := p = «rabbi-yochanan-b-napacha» ∧ final ≤ 3 * grown

theorem pool (a b m n : Nat) (x : reached «rabbi-yochanan-b-napacha» a m) (y : reached «rabbi-yochanan-b-napacha» b n) : reached «rabbi-yochanan-b-napacha» (a+b) (m+n) := by
  unfold reached at *
  grind

theorem noConverse : reached «rabbi-yochanan-b-napacha» (1+3) (6+6) ∧ ¬reached «rabbi-yochanan-b-napacha» 1 6 := by
  unfold reached at *
  grind

end Talmud.SeventhGrowth
