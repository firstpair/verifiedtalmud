import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:2:1. Rabbi Meir specifies three while Rabban Shimon ben Gamliel adds deliberation and completion stages with an exception for three.
MODEL: Compare final panels only. Model the expanded path with five deliberating and seven completing. Three denotes direct completion.
-/
namespace Talmud.IntercalationPanelStages
open Catalog

def test (v : Person) (d f : Nat) := v=«rabbi-meir» ∧ d=3 ∧ f=3 ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ (d=3 ∧ f=3 ∨ d=5 ∧ f=7)

theorem criterion (d f : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» d f ∧ ¬test «rabbi-meir» d f ↔ d=5 ∧ f=7 := by
  simp [test,«rabbi-meir»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (d f : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» d f) :
    (d-3=f-d) ∧ (d=f ↔ test «rabbi-meir» d f) := by
  simp [test,«rabbi-meir»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.IntercalationPanelStages
