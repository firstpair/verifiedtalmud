import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 3:5:2. Rabbi retains tevel precautions alongside the declared status, Rabban Shimon ben Gamliel accepts the designation.
MODEL: Compare compliance for the stated heave example by independent requirements of declared heave and additional tevel caution.
-/
namespace Talmud.DualProduceCaution
open Catalog

def test (v : Person) (d t : Prop) := d ∧ (v=«rabi» ∧ t ∨ v=«rabban-shimon-b-gamliel-(ii)»)

theorem criterion (d t : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» d t ∧ ¬test «rabi» d t ↔ d ∧ ¬t := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (d t : Prop) :
    (test «rabi» d t ↔ test «rabban-shimon-b-gamliel-(ii)» d t) ↔ (d → t) := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.DualProduceCaution
