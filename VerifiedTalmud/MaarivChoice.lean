import VerifiedTalmud.Catalog

namespace Talmud.MaarivChoice
open Catalog
set_option autoImplicit false

def evening (p : Person) (n m : Nat) := m≤n ∧ (p=«abaye» ∧ m=n ∨ p=«rava»)

theorem strict (n m : Nat) (h : evening «abaye» n m) : evening «rava» n m ∧ n-m=0 := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold evening at *
  grind

theorem difference (n m : Nat) : (evening «rava» n m ∧ ¬evening «abaye» n m) ↔ m<n := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold evening at *
  grind

end Talmud.MaarivChoice
