import VerifiedTalmud.Catalog

namespace Talmud.NorthAlternatives
open Catalog
set_option autoImplicit false

def north (p : Person) (n : Nat) := n=0 ∨ p=«rabbi-elazar-b-shimon» ∧ n=1

theorem extension (n : Nat) : (north «rabbi-elazar-b-shimon» n ∧ ¬north «rabbi-yose-b-yehudah» n) ↔ n=1 := by
  have distinct : «rabbi-elazar-b-shimon» ≠ «rabbi-yose-b-yehudah» := by decide
  unfold north at *
  grind

theorem compatible (n : Nat) (h : north «rabbi-elazar-b-shimon» n) : n≤2 ∧ n≠3 := by
  have distinct : «rabbi-elazar-b-shimon» ≠ «rabbi-yose-b-yehudah» := by decide
  unfold north at *
  grind

end Talmud.NorthAlternatives
