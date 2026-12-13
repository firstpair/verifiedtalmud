import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:3:4. Rabbi Yoḥanan transmits Rabbi Yannai’s three-year inference at needle thickness. The colleagues question four years from one and a third.
MODEL: Count thickness in thirds of a needle. Compare the lower bound with a conjectural proportional age floor. Neither measures real growth.
-/
namespace Talmud.NeedleAgeExtrapolation
open Catalog

def test (v : Person) (authority : Person) (thirds years : Nat) (linear : Prop) := v=«rabbi-yochanan-b-napacha» ∧ authority=«rabbi-yannai» ∧ 3≤thirds ∧ 3≤years ∧ (linear → thirds≤years)

theorem criterion (t y : Nat) :
    test «rabbi-yochanan-b-napacha» «rabbi-yannai» t y False ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yannai» t y True ↔ 3≤y ∧ y<t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

theorem boundary (y : Nat) :
    test «rabbi-yochanan-b-napacha» «rabbi-yannai» 4 y False ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yannai» 4 y True ↔ y=3 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

end Talmud.NeedleAgeExtrapolation
