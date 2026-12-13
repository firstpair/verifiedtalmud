import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:2:6. The discussion resolves conflicting reports about Rabbi Eliezer by distinguishing two traditions that accept both analogies or neither.
MODEL: Require each tradition to treat ear and foot alike and leave the choice of report open.
-/
namespace Talmud.EarFootAnalogies
open Catalog

def test (v : Person) (e f r : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (((r ∧ e ∧ f) ∨ (¬r ∧ ¬e ∧ ¬f)))

theorem criterion (e f : Prop) :
    test «rabbi-eliezer-b-hyrcanus» e f True ∨ test «rabbi-eliezer-b-hyrcanus» e f False ↔ (e ↔ f) := by
  simp [test] at * <;> grind

theorem boundary (e f r : Prop) (h : test «rabbi-eliezer-b-hyrcanus» e f r) :
    ¬test «rabbi-eliezer-b-hyrcanus» e f (¬r) ∧ (f ↔ r) := by
  simp [test] at * <;> grind

end Talmud.EarFootAnalogies
