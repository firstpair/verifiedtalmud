import VerifiedTalmud.Catalog

namespace Talmud.PriestlyPlural
open Catalog
set_option autoImplicit false

def plural (speaker : Person) (count : Nat) :=
  (speaker = «rav-chisda» ∧ 2 ≤ count) ∨ (speaker = «rav-huna» ∧ 1 ≤ count)

theorem test (n : Nat) :
    plural «rav-huna» n ∧ ¬plural «rav-chisda» n ↔ n = 1 := by
  simp [plural,show «rav-huna» ≠ «rav-chisda» by decide,show «rav-chisda» ≠ «rav-huna» by decide]
  omega

theorem merge (a b : Nat) (x : 0 < a) (y : 0 < b) :
    plural «rav-chisda» (a+b) ∧ plural «rav-huna» (a+b) ∧
    ((¬plural «rav-chisda» a ∧ ¬plural «rav-chisda» b) ↔ a+b = 2) := by
  simp [plural,show «rav-huna» ≠ «rav-chisda» by decide,show «rav-chisda» ≠ «rav-huna» by decide]
  omega

end Talmud.PriestlyPlural
