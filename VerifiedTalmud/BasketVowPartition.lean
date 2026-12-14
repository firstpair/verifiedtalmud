import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 26b:8. Rabbi Natan gives a counterexample to uniform dissolution.
MODEL: Count nonoverlapping portions covering the whole vow. No assumption about the unspecified contents of the basket.
-/
namespace Talmud.BasketVowPartition
open Catalog

def test (v : Person) (n a r : Nat) := v=«rabbi-natan-habavli» ∧ (a+r=n ∧ 0<a ∧ 0<r)

theorem criterion (n a r : Nat) :
    test «rabbi-natan-habavli» n a r ↔ a+r=n ∧ 0<a ∧ a<n := by
  simp [test] at * <;> grind

theorem boundary (n a r x : Nat) (q : test «rabbi-natan-habavli» n a r) :
    test «rabbi-natan-habavli» n (a+x) (r-x) ↔ x<r := by
  simp [test] at * <;> grind

end Talmud.BasketVowPartition
