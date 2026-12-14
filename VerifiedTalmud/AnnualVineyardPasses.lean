import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 87a:9. The baraita describes cultivation twice each year.
MODEL: Test only the cultivation criterion across two years using an annual minimum of two. No assertion about excess or the independent vine-height condition.
-/
namespace Talmud.AnnualVineyardPasses
open Catalog

def test (a b : Nat) := 2≤a ∧ 2≤b

theorem criterion (a b : Nat) (q : a+b=4) :
    test a b ↔ a=b := by
  simp [test] at * <;> grind

theorem boundary (a b x : Nat) (q : test a b) :
    test (a-x) (b+x) ↔ x≤a-2 := by
  simp [test] at * <;> grind

end Talmud.AnnualVineyardPasses
