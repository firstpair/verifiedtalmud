import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 72b:10. Rav Huna counts the special tree with two others but excludes it from a sale of land alone.
MODEL: Let an express transfer of the special tree augment the tree count by one. The flag for land records acquisition through reaching three trees, not an independent land sale. No implicit acquisition of the special tree is assumed.
-/
namespace Talmud.DualTreeStatus
open Catalog

def test (v : Person) (e l : Prop) (n : Nat) := v=«rav-huna» ∧ ((l ↔ 3≤n ∨ e ∧ 2≤n))

theorem criterion (n : Nat) :
    test «rav-huna» True True n ∧ test «rav-huna» False False n ↔ n=2 := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    test «rav-huna» True True n ∧ test «rav-huna» False True n ↔ 3≤n := by
  simp [test] at * <;> grind

end Talmud.DualTreeStatus
