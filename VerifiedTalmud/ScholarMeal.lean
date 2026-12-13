import VerifiedTalmud.Catalog

namespace Talmud.ScholarMeal
open Catalog
set_option autoImplicit false

def house (p : Person) (o b n : Nat) := p=«obed-edom» ∧ (o=8 ∧ o+b=62 ∧ b=9*n)

theorem rest (o b n : Nat) (h : house «obed-edom» o b n) : b=54 ∧ n=6 := by
  unfold house at *
  grind

theorem missing (o b n : Nat) (h : house «obed-edom» o b n) : o+8*n<62 ∧ 62-(o+8*n)=n := by
  unfold house at *
  grind

end Talmud.ScholarMeal
