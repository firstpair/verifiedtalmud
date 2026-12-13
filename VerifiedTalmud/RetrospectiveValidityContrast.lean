import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 15b:13-15. The discussion reconciles Rabbi’s retrospective ruling with his disagreement with Rabbi Hiyya by distinguishing origin of attachment.
MODEL: Use advance and retrospective validity only. Restrict Rabbi Hiyya to the unqualified proposal in the initial comparison. No practical procedure is inferred.
-/
namespace Talmud.RetrospectiveValidityContrast
open Catalog

def test (v : Person) (a r : Prop) := v=«rabi» ∧ a ∧ r ∨ v=«rabbi-chiyya»

theorem criterion (a r : Prop) :
    test «rabi» a r ∧ ¬test «rabi» a (¬r) ↔ a ∧ r := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

theorem boundary (a r : Prop) :
    test «rabbi-chiyya» a r ∧ ¬test «rabi» a r ↔ ¬a ∨ ¬r := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

end Talmud.RetrospectiveValidityContrast
