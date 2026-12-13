import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 3:5:2. Rabbi Yohanan and Reish Lakish disagree on warnings about wine and haircutting when impurity cannot be warned against.
MODEL: For the cemetery case only, record the two warning flags. Use the reports as presented without extending the disagreement beyond this setting.
-/
namespace Talmud.CemeteryWarningScope
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ a ∧ b ∨ v=«rabbi-shimon-b-lakish» ∧ ¬a ∧ ¬b

theorem criterion (a b : Prop) :
    test «rabbi-yochanan-b-napacha» a b ∨ test «rabbi-shimon-b-lakish» a b ↔ (a ↔ b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b : Prop) (q : test «rabbi-yochanan-b-napacha» a b ∨ test «rabbi-shimon-b-lakish» a b) :
    (test «rabbi-yochanan-b-napacha» a b ↔ b) ∧ (test «rabbi-shimon-b-lakish» a b ↔ ¬a) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.CemeteryWarningScope
