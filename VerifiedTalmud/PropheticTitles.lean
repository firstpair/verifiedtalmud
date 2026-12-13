import VerifiedTalmud.Catalog

namespace Talmud.PropheticTitles
open Catalog
set_option autoImplicit false

def title (p : Person) (n : Nat) := n=0 ∨ (p=«jeremiah» ∧ n=1) ∨ (p=«daniel» ∧ n=2)

theorem shared (n : Nat) : (title «jeremiah» n ∧ title «daniel» n) ↔ n=0 := by
  have distinct : «jeremiah» ≠ «daniel» := by decide
  unfold title at *
  grind

theorem restore (n : Nat) : (title «jeremiah» n ∨ title «daniel» n) ↔ n<3 := by
  have distinct : «jeremiah» ≠ «daniel» := by decide
  unfold title at *
  grind

end Talmud.PropheticTitles
