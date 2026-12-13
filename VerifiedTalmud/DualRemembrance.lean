import VerifiedTalmud.Catalog

namespace Talmud.DualRemembrance
open Catalog
set_option autoImplicit false

def credit (p : Person) (n m : Nat) := (p=«rav-chisda» ∨ p=«rabbah-b-nachmani») ∧ m=2*n

theorem save (n m : Nat) (x : credit «rav-chisda» n m) : m-n=n ∧ (n<m ↔ 0<n) := by
  have distinct : «rav-chisda» ≠ «rabbah-b-nachmani» := by decide
  unfold credit at *
  grind

theorem pair (n m k j : Nat) (x : credit «rav-chisda» n m) (y : credit «rabbah-b-nachmani» k j) : credit «rav-chisda» (n+k) (m+j) ∧ m+j=2*(n+k) := by
  have distinct : «rav-chisda» ≠ «rabbah-b-nachmani» := by decide
  unfold credit at *
  grind

end Talmud.DualRemembrance
