import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 14b:7-11. The two reports about Rabbi Meir assess silence differently for mamzer and halal allegations.
MODEL: Limit to the two allegations, with silence on each independently recorded. The second index denotes Rabbi Shimon ben Elazar’s version of Rabbi Meir, the first the other report.
-/
namespace Talmud.SilenceTwoAllegations
open Catalog

def test (v : Person) (m h : Prop) := v=«rabbi-meir» ∧ ¬m ∨ v=«rabbi-shimon-b-elazar» ∧ ¬h

theorem criterion (m h : Prop) :
    ¬(test «rabbi-meir» m h ↔ test «rabbi-shimon-b-elazar» m h) ↔ (m ∨ h) ∧ ¬(m ∧ h) := by
  simp [test,«rabbi-meir»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (m h : Prop) :
    (test «rabbi-meir» m h ∧ test «rabbi-shimon-b-elazar» m h ↔ ¬(m ∨ h)) ∧ (¬test «rabbi-meir» m h ∧ ¬test «rabbi-shimon-b-elazar» m h ↔ m ∧ h) := by
  simp [test,«rabbi-meir»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.SilenceTwoAllegations
