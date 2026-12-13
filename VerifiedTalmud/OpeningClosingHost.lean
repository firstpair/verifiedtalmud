import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:2:13. Zeira appeals to Rav Huna’s rule that the opener closes after deferring the loaf to his host Abbahu.
MODEL: Model the initial reply as leaving the opening to Abbahu and test consistency of later assignments, without resolving the objection that follows.
-/
namespace Talmud.OpeningClosingHost
open Catalog

def test (v : Person) (opens closes : Person) := v=«rav-huna» ∧ opens=closes

theorem criterion (x : Person) (_h : test «rav-huna» «rabbi-abahu» x) :
    x≠«rav-zera» ∧ ¬test «rav-huna» x «rav-zera» := by
  simp [test,«rav-huna»,«rav-zera»,«rabbi-abahu»] at * <;> grind

theorem boundary (x : Person) :
    ¬(test «rav-huna» x «rav-zera» ∧ test «rav-huna» x «rabbi-abahu») := by
  simp [test,«rav-huna»,«rav-zera»,«rabbi-abahu»] at * <;> grind

end Talmud.OpeningClosingHost
