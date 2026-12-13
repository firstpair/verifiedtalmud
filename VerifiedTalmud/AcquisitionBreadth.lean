import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 24b:4-6. Rav gives the acquisition general force. Shmuel limits it to matters in the passage. An express exclusion could still remove a particular consequence.
MODEL: Model these two scope tests and an independent exclusion, without deciding the proposed tannaitic alignments.
-/
namespace Talmud.AcquisitionBreadth
open Catalog

def test (v : Person) (listed excluded : Prop) := ¬excluded ∧ (listed ∨ v=«rav»)

theorem split (l e : Prop) :
    (test «rav» l e ∧ ¬test «shmuel-(amora)» l e) ↔ ¬l ∧ ¬e := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem infer (l e : Prop) (h : ¬test «rav» l e) :
    e ∧ ¬test «shmuel-(amora)» l e := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.AcquisitionBreadth
