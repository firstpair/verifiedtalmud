import VerifiedTalmud.Catalog

namespace Talmud.CityBlasts
open Catalog
set_option autoImplicit false

def signal (p : Person) (a b c : Nat) := p=«mar-keshisha-son-of-rav-hisda» ∧ a=3 ∧ b=3 ∧ c≤a+b

theorem limit (a b c : Nat) (h : signal «mar-keshisha-son-of-rav-hisda» a b c) : a+b=6 ∧ c≤6 := by
  unfold signal at *
  grind

theorem counter : signal «mar-keshisha-son-of-rav-hisda» 3 3 0 ∧ signal «mar-keshisha-son-of-rav-hisda» 3 3 6 := by
  unfold signal at *
  grind

end Talmud.CityBlasts
