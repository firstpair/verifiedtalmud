import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 3:1:11. Rabbi Zeira requires replacement of the redirected charity in Homs while Rabbi Ila does not.
MODEL: For a diverted amount d and replacements already made r, model the additional sum still owed under each opinion. Assume no other losses or fees.
-/
namespace Talmud.CharityReplacementGap
open Catalog

def test (v : Person) (d r x : Nat) := v=«rav-zera» ∧ x=d-r ∨ v=«rabbi-ila-jerusalem» ∧ x=0

theorem criterion (d r x : Nat) (q : test «rav-zera» d r x) :
    test «rabbi-ila-jerusalem» d r x ↔ d≤r := by
  simp [test,«rav-zera»,«rabbi-ila-jerusalem»] at * <;> grind

theorem boundary (d r x y : Nat) (q : test «rav-zera» d r x) (h : y≤x) :
    test «rav-zera» d (r+y) (x-y) ∧ (test «rabbi-ila-jerusalem» d (r+y) (x-y) ↔ y=x) := by
  simp [test,«rav-zera»,«rabbi-ila-jerusalem»] at * <;> grind

end Talmud.CharityReplacementGap
