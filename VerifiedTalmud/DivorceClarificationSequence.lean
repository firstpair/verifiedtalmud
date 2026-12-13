import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 78a:17. Rabbi and Rabbi Shimon ben Elazar disagree whether identification of the document suffices without a repeated delivery.
MODEL: Assume a qualifying initial receipt in one of the cited scenarios. Flags mean corrective words, recovery, and renewed transfer with those words.
-/
namespace Talmud.DivorceClarificationSequence
open Catalog

def test (v : Person) (c r d : Prop) := c ∧ (v=«rabi» ∨ v=«rabbi-shimon-b-elazar» ∧ r ∧ d)

theorem criterion (c r d : Prop) :
    test «rabi» c r d ∧ ¬test «rabbi-shimon-b-elazar» c r d ↔ c ∧ (¬r ∨ ¬d) := by
  simp [test,«rabi»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (c r d : Prop) :
    test «rabbi-shimon-b-elazar» c r True ∧ test «rabbi-shimon-b-elazar» c True d ↔ test «rabbi-shimon-b-elazar» c r d := by
  simp [test,«rabi»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.DivorceClarificationSequence
