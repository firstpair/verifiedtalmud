import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 78b:13-14. Rav distinguishes return of the animal and Samuel distinguishes the direction of requisition.
MODEL: Compare duties to supply replacement in this public-service case. Hold the other terms of hire fixed.
-/
namespace Talmud.RequisitionDirectionCases
open Catalog

def test (v : Person) (r d : Prop) := v=«rav» ∧ ¬r ∨ v=«shmuel-(amora)» ∧ ¬d

theorem criterion (r d : Prop) :
    test «rav» r d ∧ ¬test «shmuel-(amora)» r d ↔ ¬r ∧ d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r d : Prop) :
    test «shmuel-(amora)» r d ∧ ¬test «rav» r d ↔ r ∧ ¬d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.RequisitionDirectionCases
