import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 7:1:9. Rabbi Yose ben Hanina’s special seventh-year endive case is restricted to before Rabbi’s import permission.
MODEL: After the change let the ordinary classification govern both years. Do not assume what that ordinary answer is or extend this susceptibility rule to other produce.
-/
namespace Talmud.EndiveImportParity
open Catalog

def test (v w : Person) (i s b : Prop) := v=«rabbi-yose-b-chanina» ∧ w=«rabi» ∧ (b ∨ (¬i ∧ s))

theorem criterion (s b : Prop) :
    test «rabbi-yose-b-chanina» «rabi» False s b ∧ ¬test «rabbi-yose-b-chanina» «rabi» True s b ↔ s ∧ ¬b := by
  simp [test,«rabbi-yose-b-chanina»,«rabi»] at * <;> grind

theorem boundary (i b : Prop) :
    (test «rabbi-yose-b-chanina» «rabi» i True b ↔ test «rabbi-yose-b-chanina» «rabi» i False b) ↔ i ∨ b := by
  simp [test,«rabbi-yose-b-chanina»,«rabi»] at * <;> grind

end Talmud.EndiveImportParity
