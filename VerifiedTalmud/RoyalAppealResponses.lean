import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 12b:14-15. The exposition contrasts families coming forward for David and hiding from Ahasuerus.
MODEL: Idealize the stated universal reactions in the same positive number n of eligible families. Count voluntary approaches a and concealments c, with no claim of historical totals.
-/
namespace Talmud.RoyalAppealResponses
open Catalog

def test (v : Person) (n a c : Nat) := 0<n ∧ ((v=«king-david» ∧ a=n ∧ c=0) ∨ (v=«ahasuerus» ∧ c=n ∧ a=0))

theorem criterion (n a c : Nat) (h : test «king-david» n a c ∨ test «ahasuerus» n a c) :
    a+c=n ∧ (test «king-david» n a c ↔ a>c) := by
  simp [test,«king-david»,«ahasuerus»] at * <;> grind

theorem boundary (n a c : Nat) (q : test «king-david» n a c) :
    test «ahasuerus» n c a ∧ ¬test «ahasuerus» n a c ∧ a-c=n := by
  simp [test,«king-david»,«ahasuerus»] at * <;> grind

end Talmud.RoyalAppealResponses
