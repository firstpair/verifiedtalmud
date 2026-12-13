import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:2:17. Rabban Shimon ben Gamliel uses a dog’s ability to search and Rabbi Yohanan reports three handbreadths.
MODEL: Compare the reported depth proxy with actual inaccessibility. Treat three as sufficient, measuring in whole handbreadths.
-/
namespace Talmud.BuriedLeavenDepth
open Catalog

def test (v : Person) (d : Prop) (x : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ¬d ∨ v=«rabbi-yochanan-b-napacha» ∧ 3≤x

theorem criterion (d : Prop) (x : Nat) :
    (test «rabban-shimon-b-gamliel-(ii)» d x ↔ test «rabbi-yochanan-b-napacha» d x) ↔ (d ↔ x<3) := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d : Prop) (x y : Nat) (_q : test «rabban-shimon-b-gamliel-(ii)» d x) (_h : ¬test «rabbi-yochanan-b-napacha» d x) :
    test «rabbi-yochanan-b-napacha» d (x+y) ↔ 3-x≤y := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.BuriedLeavenDepth
