import VerifiedTalmud.Catalog

namespace Talmud.LetterOutputCounts
open Catalog
set_option autoImplicit false

def change (p : Person) (n m : Nat) := (p=«rav-sheshet» ∧ m=n+1) ∨ (p=«rava» ∧ m=n)

theorem distinguish (n m : Nat) (x : change «rav-sheshet» n m ∨ change «rava» n m) : (m>n ↔ change «rav-sheshet» n m) ∧ n≤m := by
  have distinct : «rav-sheshet» ≠ «rava» := by decide
  unfold change at *
  grind

theorem threshold (m : Nat) : (change «rav-sheshet» 1 m ∨ change «rava» 1 m) ↔ (m=1 ∨ m=2) := by
  have distinct : «rav-sheshet» ≠ «rava» := by decide
  unfold change at *
  grind

end Talmud.LetterOutputCounts
