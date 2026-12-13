import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 70b:6-7. Rav’s reported rule requires teaching before the personal case. Rav Mattana recalls the same teaching independently.
MODEL: Separate the interested scholar’s standing from corroboration of the teaching. Use strict chronological priority.
-/
namespace Talmud.InterestedTeacher
open Catalog

def test (v : Person) (lesson caseTime : Nat) (confirmed : Prop) := v=«rav» ∧ lesson<caseTime ∨ v=«rav-matenah» ∧ (confirmed ∨ lesson<caseTime)

theorem criterion (l c : Nat) (p : Prop) :
    test «rav-matenah» l c p ∧ ¬test «rav» l c p ↔ p ∧ c≤l := by
  simp [test,«rav»,«rav-matenah»] at * <;> grind

theorem boundary (l c k : Nat) (h : test «rav» l c False) :
    test «rav-matenah» (l+k) c False ↔ k<c-l := by
  simp [test,«rav»,«rav-matenah»] at * <;> grind

end Talmud.InterestedTeacher
