import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 102a:15-16. Rav tells Rav Huna to leave a handbreadth of covering overnight before extending the shade.
MODEL: Use whole handbreadths. Express the advice as retaining at least one while opening some space for air. Assume all rolled material is restored next day.
-/
namespace Talmud.OvernightMatRemainder
open Catalog

def test (v w : Person) (n r : Nat) := v=«rav» ∧ w=«rav-huna» ∧ (0<r ∧ 1≤n-r)

theorem criterion (n r : Nat) (h : test «rav» «rav-huna» n r) :
    2≤n ∧ r≤n-1 ∧ n-r+r=n := by
  simp [test,«rav»,«rav-huna»] at * <;> grind

theorem boundary (n r k : Nat) (h : test «rav» «rav-huna» n r) :
    test «rav» «rav-huna» n (r+k) ↔ k<n-r := by
  simp [test,«rav»,«rav-huna»] at * <;> grind

end Talmud.OvernightMatRemainder
