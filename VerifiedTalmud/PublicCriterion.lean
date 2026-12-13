import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 69a:9-11. Rav Naḥman tests Rav Huna’s public Sabbath criterion against Rabbi Meir’s wider suspicion principle.
MODEL: Limit to a single breach. Model the proposed comparison, without resolving the larger dispute.
-/
namespace Talmud.PublicCriterion
open Catalog

def test (v : Person) (sabbath publicAct : Prop) := v=«rabbi-meir» ∨ (sabbath ∧ publicAct)

theorem difference (s p : Prop) :
    (test «rabbi-meir» s p ∧ ¬test «rav-huna» s p) ↔ ¬s ∨ ¬p := by
  simp [test,«rav-huna»,«rabbi-meir»] at * <;> grind

theorem observe (s : Prop) :
    (test «rav-huna» s True ↔ test «rav-huna» s False) ↔ ¬s := by
  simp [test,«rav-huna»,«rabbi-meir»] at * <;> grind

end Talmud.PublicCriterion
