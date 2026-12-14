import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 27b:11. Rabbah and Rav Yosef exchange meals under the first-day restriction transmitted from Rav.
MODEL: Assume distinct original suppliers and an assignment of one meal to each. Test only the prohibition of one’s own food on the first day.
-/
namespace Talmud.ExchangedMourningMeals
open Catalog

def test (v w : Person) (a b x y : Nat) := v=«rabbah-b-nachmani» ∧ w=«rav-yosef-b-chiyya» ∧ (a≠b ∧ (x=a ∨ x=b) ∧ (y=a ∨ y=b) ∧ x≠a ∧ y≠b)

theorem criterion (a b x y : Nat) (h : test «rabbah-b-nachmani» «rav-yosef-b-chiyya» a b x y) :
    x=b ∧ y=a ∧ x≠y := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (a b x y : Nat) (h : test «rabbah-b-nachmani» «rav-yosef-b-chiyya» a b x y) :
    test «rabbah-b-nachmani» «rav-yosef-b-chiyya» x y a b ∧ ¬test «rabbah-b-nachmani» «rav-yosef-b-chiyya» a b y x := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.ExchangedMourningMeals
