import VerifiedTalmud.Catalog

namespace Talmud.SprinklingContrast
open Catalog
set_option autoImplicit false

def day (p : Person) (n : Nat) := p=«rabbi-meir» ∧ 1≤n ∧ n≤7 ∨ p=«rabbi-yose-b-chalafta» ∧ (n=3 ∨ n=7)

theorem nested (n : Nat) (h : day «rabbi-yose-b-chalafta» n) : day «rabbi-meir» n ∧ n≠1 ∧ n≠6 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold day at *
  grind

theorem pair (n m : Nat) (h : day «rabbi-yose-b-chalafta» n) (j : day «rabbi-yose-b-chalafta» m) (a : n<m) : m=n+4 ∧ n+m=10 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold day at *
  grind

end Talmud.SprinklingContrast
