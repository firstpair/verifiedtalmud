import VerifiedTalmud.Catalog

namespace Talmud.MultipleBuyers
open Catalog
set_option autoImplicit false

def buyers (p : Person) (n : Nat) := p=«rav-huna» ∧ n=1 ∨ p=«rav-chisda» ∧ 1≤n ∧ n≤100

theorem range (n : Nat) : (buyers «rav-chisda» n ∧ ¬buyers «rav-huna» n) ↔ 2≤n ∧ n≤100 := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold buyers at *
  grind

theorem combine (a b : Nat) (x : buyers «rav-chisda» a) (y : buyers «rav-chisda» b) : ¬buyers «rav-huna» (a+b) ∧ (buyers «rav-chisda» (a+b) ↔ b≤100-a) := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold buyers at *
  grind

end Talmud.MultipleBuyers
