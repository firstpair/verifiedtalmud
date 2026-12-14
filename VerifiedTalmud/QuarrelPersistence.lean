import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 7a:5-6. Rav Huna compares widening conflict to a breach that continues to widen, followed by a bridge analogy.
MODEL: Represent entrenchment as an absorbing state along three observations, using the implication only after the threshold has been reached. This is the metaphor’s logic, not a prediction about disputes.
-/
namespace Talmud.QuarrelPersistence
open Catalog

def test (v : Person) (a b c : Prop) := v=«rav-huna» ∧ ((a → b) ∧ (b → c))

theorem criterion (a b c : Prop) (h : test «rav-huna» a b c) :
    (a → c) ∧ (¬c → ¬b ∧ ¬a) := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    test «rav-huna» a True c ∧ test «rav-huna» a False c ↔ ¬a ∧ c := by
  simp [test] at * <;> grind

end Talmud.QuarrelPersistence
