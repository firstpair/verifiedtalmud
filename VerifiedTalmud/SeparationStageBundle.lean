import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:1:6. Jonah reads Yehuda as treating removal as completion and Shimon ben Elazar as treating it as commencement. Yose disputes the latter attribution.
MODEL: Test Jonah’s reading against the three stated obstacles without resolving the attribution.
-/
namespace Talmud.SeparationStageBundle
open Catalog

def test (v : Person) (authority : Person) (minor stranger sabbath : Prop) := v=«rabbi-yonah» ∧ (authority=«rabbi-yehudah-b-ilai» ∨ authority=«rabbi-shimon-b-elazar» ∧ ¬minor ∧ ¬stranger ∧ ¬sabbath)

theorem criterion (m s h : Prop) :
    test «rabbi-yonah» «rabbi-yehudah-b-ilai» m s h ∧ ¬test «rabbi-yonah» «rabbi-shimon-b-elazar» m s h ↔ m ∨ s ∨ h := by
  simp [test,«rabbi-yonah»,«rabbi-yehudah-b-ilai»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (m s : Prop) :
    test «rabbi-yonah» «rabbi-shimon-b-elazar» m s False ∧ ¬test «rabbi-yonah» «rabbi-shimon-b-elazar» m s True ↔ ¬m ∧ ¬s := by
  simp [test,«rabbi-yonah»,«rabbi-yehudah-b-ilai»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.SeparationStageBundle
