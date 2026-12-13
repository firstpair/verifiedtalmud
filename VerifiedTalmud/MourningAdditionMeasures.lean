import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:7:13. Reports in the names of Rabbi Hiyya bar Abba and Rabbi Yohanan favor any addition after an initial handbreadth over the three-finger alternative.
MODEL: Measure in whole fingerbreadths and take the initial handbreadth as four. Compare minima for a single addition, without assigning the opposing report.
-/
namespace Talmud.MourningAdditionMeasures
open Catalog

def test (v w : Person) (b : Prop) (x y : Nat) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (4≤x ∧ (b ∧ 0<y ∨ ¬b ∧ 3≤y))

theorem criterion (x y : Nat) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» True x y ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False x y ↔ 4≤x ∧ (y=1 ∨ y=2) := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem boundary (x y : Nat) (q : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» False x y) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» True x y ∧ 7≤x+y ∧ (x+y=7 ↔ x=4 ∧ y=3) := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.MourningAdditionMeasures
