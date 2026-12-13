import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 115b:10-12. Rabbi Yehoshua ben Korha and Rabbi differ on the priests at Sinai, prompting a search for another allusion.
MODEL: Compare availability of the direct Sinai allusion with the alternative reading of sanctification through honored ones. The alternative is tested as support without attributing it to either tanna.
-/
namespace Talmud.FirstbornAllusion
open Catalog

def test (v : Person) (d h : Prop) := v=«rabbi-yehoshua-b-korha» ∧ h ∨ v=«rabi» ∧ (d ∨ h)

theorem criterion (d h : Prop) :
    test «rabi» d h ∧ ¬test «rabbi-yehoshua-b-korha» d h ↔ d ∧ ¬h := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabi»] at * <;> grind

theorem boundary (d h : Prop) :
    test «rabbi-yehoshua-b-korha» d h ∧ test «rabi» d h ∧ ¬test «rabi» d False ↔ h ∧ ¬d := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabi»] at * <;> grind

end Talmud.FirstbornAllusion
