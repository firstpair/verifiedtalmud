import VerifiedTalmud.Catalog

namespace Talmud.FruitMonths
open Catalog
set_option autoImplicit false

def stay (p : Person) (priest : Bool) (months : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ months ≤ 1 + priest.toNat

theorem sensitivity (n : Nat) :
    stay «rabbi-yehudah-b-ilai» true n ∧ ¬stay «rabbi-yehudah-b-ilai» false n ↔ n = 2 := by
  simp [stay]
  omega

theorem extension (n : Nat) :
    stay «rabbi-yehudah-b-ilai» true (n+1) ↔ stay «rabbi-yehudah-b-ilai» false n := by
  simp [stay]

end Talmud.FruitMonths
