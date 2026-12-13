import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 89b:7. Yoḥanan ben Zakkai weighs misuse after teaching against an inference of ignorance after silence.
MODEL: Represent the two possibilities independently. A risk need not materialize. The eventual decision to teach is not a prediction of misuse.
-/
namespace Talmud.TeachingRiskDilemma
open Catalog

def test (v : Person) (teach misuse presume : Prop) := v=«rabban-yochanan-b-zakkai» ∧ (teach ∧ misuse ∨ ¬teach ∧ presume)

theorem criterion (m p : Prop) :
    (∀ t : Prop, test «rabban-yochanan-b-zakkai» t m p) ↔ m ∧ p := by
  constructor
  · intro h
    exact ⟨by simpa [test] using h True,by simpa [test] using h False⟩
  · intro h t
    simp [test] at * <;> grind

theorem boundary (m p : Prop) :
    ¬test «rabban-yochanan-b-zakkai» True m p ∧ test «rabban-yochanan-b-zakkai» False m p ↔ ¬m ∧ p := by
  simp [test] at * <;> grind

end Talmud.TeachingRiskDilemma
