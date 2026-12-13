import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 3:5:10. Rabbi Abba reports agreement between Rabbi Yohanan and Resh Lakish on majority nullification for rabbinic tevel.
MODEL: Restrict to two-component mixtures under that reported rule and model strict numerical majority. Do not extend it to biblical status or resolve the oil objection.
-/
namespace Talmud.RabbinicTevelMerger
open Catalog

def test (v w : Person) (x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ (x<y)

theorem criterion (x y a b : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» x y) (q : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» (x+a) (y+b) ∧ (y+b)-(x+a)=(y-x)+(b-a) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem boundary (x y a b : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» x y) (q : b≤a) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» (x+a) (y+b) ↔ a-b<y-x := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.RabbinicTevelMerger
