import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 33a:12-15. Rav Yosef explains the placement of mention and request for rain by different functions.
MODEL: Use distinct blessing slots for resurrection and sustenance. Test whether the proposed placement is responsive to mention or to request without encoding liturgical validity elsewhere.
-/
namespace Talmud.RainPlacementFunctions
open Catalog

def test (v : Person) (r : Prop) (a b x : Nat) := v=«rav-yosef-b-chiyya» ∧ (a≠b ∧ (r ∧ x=a ∨ ¬r ∧ x=b))

theorem criterion (a b x y : Nat) (q : test «rav-yosef-b-chiyya» True a b x) (h : test «rav-yosef-b-chiyya» False a b y) :
    x≠y ∧ ¬test «rav-yosef-b-chiyya» False a b x := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) (a b x y : Nat) (q : test «rav-yosef-b-chiyya» r a b x) (h : test «rav-yosef-b-chiyya» (¬r) a b y) :
    x+y=a+b ∧ test «rav-yosef-b-chiyya» r b a y := by
  simp [test] at * <;> grind

end Talmud.RainPlacementFunctions
