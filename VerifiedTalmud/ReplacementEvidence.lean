import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 47b:2-3. Rava distinguishes a completed transaction from prospective permission in the creditors’ case.
MODEL: Test the possible defense that an effective completed substitution need not have been permissible initially.
-/
namespace Talmud.ReplacementEvidence
open Catalog

def test (v : Person) (permitted completed : Prop) := v=«rava» ∧ (permitted → completed)

theorem independence (c : Prop) :
    (test «rava» True c ∧ test «rava» False c) ↔ c := by
  simp [test] at * <;> grind

theorem obstruction (p c : Prop) :
    (test «rava» p c ∧ ¬test «rava» c p) ↔ c ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.ReplacementEvidence
