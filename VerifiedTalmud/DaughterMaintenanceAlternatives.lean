import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 54a:3-5. Rav Pappa leaves support unresolved when the fine replaces a marriage settlement.
MODEL: Compare strict dependence on a settlement with allowing a substitute rationale where dismissal is barred. Vary only the two grounds under discussion.
-/
namespace Talmud.DaughterMaintenanceAlternatives
open Catalog

def test (v : Person) (c d s : Prop) := v=«rav-pappa» ∧ (c ∨ d ∧ s)

theorem criterion (c d : Prop) :
    test «rav-pappa» c d True ∧ ¬test «rav-pappa» c d False ↔ d ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c d : Prop) :
    (test «rav-pappa» c d False ∧ test «rav-pappa» c d True ↔ c) := by
  simp [test] at * <;> grind

end Talmud.DaughterMaintenanceAlternatives
