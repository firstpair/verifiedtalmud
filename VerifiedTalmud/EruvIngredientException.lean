import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:1:2. The cited Rabbi Eliezer rule excludes water and salt as eruv ingredients.
MODEL: Test a choice from separate alternatives rather than a mixture. Count the two disjoint exclusions in an otherwise qualifying inventory.
-/
namespace Talmud.EruvIngredientException
open Catalog

def test (v : Person) (allItems water salt : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ water+salt<allItems

theorem criterion (a w s : Nat) :
    test «rabbi-eliezer-b-hyrcanus» a w 0 ∧ ¬test «rabbi-eliezer-b-hyrcanus» a w s ↔ w<a ∧ a≤w+s := by
  simp [test] at * <;> grind

theorem boundary (a w s k : Nat) :
    test «rabbi-eliezer-b-hyrcanus» (a+k) (w+k) s ↔ test «rabbi-eliezer-b-hyrcanus» a w s := by
  simp [test] at * <;> grind

end Talmud.EruvIngredientException
