import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 21a:23-25. Rabbi Hiyya answers Rav with a sub-olive portion completing an egg-volume of food.
MODEL: Use a common integral unit, a fixed positive portion and an exact combined egg measure. Consider only the two quantity tests.
-/
namespace Talmud.SubthresholdFoodCombination
open Catalog

def test (v w : Person) (a b o e : Nat) := v=«rav» ∧ w=«rabbi-chiyya» ∧ (a<o ∧ b<e ∧ a+b=e)

theorem criterion (a b o e : Nat) (h : test «rav» «rabbi-chiyya» a b o e) :
    0<a ∧ e-b=a ∧ e<b+o := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

theorem boundary (a b o e x : Nat) (h : test «rav» «rabbi-chiyya» a b o e) :
    (o≤a+x ↔ o-a≤x) ∧ 0<o-a := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

end Talmud.SubthresholdFoodCombination
