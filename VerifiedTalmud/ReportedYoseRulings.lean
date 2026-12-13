import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 83a:4. Rav’s school and Shmuel report following Rabbi Yose on different pairs of issues.
MODEL: Record four issue flags for agreement on androgynos, grafting, protracted labor, and proscription. Test proposed common policies against positive endorsements only. Silence does not imply dissent.
-/
namespace Talmud.ReportedYoseRulings
open Catalog

def test (v : Person) (a g l p : Prop) := v=«rav» ∧ a ∧ g ∨ v=«shmuel-(amora)» ∧ l ∧ p

theorem criterion (a g l p : Prop) :
    (test «rav» a g l p ∧ test «shmuel-(amora)» a g l p) ↔ ¬(¬a ∨ ¬g ∨ ¬l ∨ ¬p) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a g l p : Prop) (q : ¬test «shmuel-(amora)» a g l p) :
    (test «shmuel-(amora)» a g True p ∧ test «shmuel-(amora)» a g l True) ↔ False := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ReportedYoseRulings
