import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 4:2:5. The objection adduces Shimon the Just using different ramps despite rejecting arrogance as his motive.
MODEL: Test the proposed exclusive explanation against an alternative of ritual distinction. No cost estimate is needed.
-/
namespace Talmud.RampMotiveChallenge
open Catalog

def test (v : Person) (arrogance distinction exclusive : Prop) := v=«shimon-hatzaddik» ∧ ¬arrogance ∧ (arrogance ∨ distinction) ∧ (exclusive → arrogance)

theorem criterion (a d : Prop) :
    test «shimon-hatzaddik» a d False ∧ ¬test «shimon-hatzaddik» a d True ↔ ¬a ∧ d := by
  simp [test] at * <;> grind

theorem boundary (d e : Prop) :
    (∃ a, test «shimon-hatzaddik» a d e) ↔ d ∧ ¬e := by
  constructor
  · rintro ⟨a,h⟩
    simp [test] at h <;> grind
  · intro h
    exact ⟨False,by simp [test] <;> grind⟩

end Talmud.RampMotiveChallenge
