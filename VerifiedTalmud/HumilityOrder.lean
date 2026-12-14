import VerifiedTalmud.Catalog

namespace Talmud.HumilityOrder
open Catalog
set_option autoImplicit false

def comparison (p : Person) (m a : Nat) := (p=«moses» ∨ p=«aaron») ∧ a<m

theorem shared (m a : Nat) (h : comparison «moses» m a) : comparison «aaron» m a ∧ ¬comparison «aaron» a m := by
  have distinct : «moses» ≠ «aaron» := by decide
  unfold comparison at *
  grind

theorem noRanking (a m n : Nat) (x : comparison «moses» m a) (y : comparison «aaron» n a) : a<min m n ∧ comparison «moses» n a ∧ comparison «aaron» m a := by
  have distinct : «moses» ≠ «aaron» := by decide
  unfold comparison at *
  grind

end Talmud.HumilityOrder
