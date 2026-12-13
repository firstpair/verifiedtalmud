import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 80b:1-3. Rabbi uses development of the signs and Rabban Shimon ben Gamliel cites survival for thirty days in the discussion of delayed birth.
MODEL: Compare positive evidentiary tests only. Absence of one is no adverse classification or medical inference.
-/
namespace Talmud.ThirtyDayEvidence
open Catalog

def test (v : Person) (signs : Prop) (days : Nat) := (v=«rabi» ∧ signs) ∨ (v=«rabban-shimon-b-gamliel-(ii)» ∧ 30≤days)

theorem split (s : Prop) (d : Nat) :
    (test «rabi» s d ∧ ¬test «rabban-shimon-b-gamliel-(ii)» s d) ↔ s ∧ d<30 := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabi»] at * <;> grind

theorem cross (s : Prop) (a b : Nat) :
    (¬test «rabban-shimon-b-gamliel-(ii)» s a ∧ test «rabban-shimon-b-gamliel-(ii)» s (a+b) ∧ ¬test «rabi» s (a+b)) ↔ a<30 ∧ 30-a≤b ∧ ¬s := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabi»] at * <;> grind

end Talmud.ThirtyDayEvidence
