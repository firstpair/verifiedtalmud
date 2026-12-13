import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:4:4. Abba Shaul is introduced by a reversal formula but the following words repeat the earlier outcomes.
MODEL: Test the printed wording without emendation. The earlier pair is oath for father appointment and none for court appointment. Flag r applies the reversal formula to those outcomes. This does not select a historical reading.
-/
namespace Talmud.GuardianReversalProblem
open Catalog

def test (v : Person) (r f c : Prop) := v=«abba-shaul» ∧ ((f ↔ ¬r) ∧ (c ↔ r))

theorem criterion (r : Prop) :
    test «abba-shaul» r True False ↔ ¬r := by
  simp [test] at * <;> grind

theorem boundary (r f c p : Prop) (q : test «abba-shaul» r f c) (h : test «abba-shaul» p (¬f) (¬c)) :
    ¬(p ↔ r) ∧ ¬test «abba-shaul» r (¬f) c := by
  simp [test] at * <;> grind

end Talmud.GuardianReversalProblem
