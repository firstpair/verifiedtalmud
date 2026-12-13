import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 18b:7-9. The comparison of three, four and five corners is challenged by a special textual inclusion.
MODEL: Compare the two readings only for these counts. Do not infer a general rule about excess cloth.
-/
namespace Talmud.FourCornerExpansion
open Catalog

def test (incl : Prop) (n : Nat) := n=4 ∨ incl ∧ n=5

theorem criterion (n : Nat) :
    test True n ∧ ¬test False n ↔ n=5 := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) (h : 3≤n) (q : n≤5) :
    ¬test True n ∧ ¬test False n ↔ n=3 := by
  simp [test] at * <;> grind

end Talmud.FourCornerExpansion
