import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 48a:5-6. Rabbi Yishmael reads the prohibition through impurity transmitted by entering.
MODEL: Compare this criterion with the preceding human-body reading. Model agreement conditional on the correspondence, not a complete impurity taxonomy.
-/
namespace Talmud.EntranceCriterion
open Catalog

def test (v : Person) (entry : Prop) := v=«rabbi-yishmael-b-elisha» ∧ entry

theorem mismatch (h e : Prop) :
    ¬(test «rabbi-yishmael-b-elisha» e ↔ h) ↔ (e ∧ ¬h) ∨ (h ∧ ¬e) := by
  simp [test] at * <;> grind

theorem bridge (h e f g : Prop) (x : test «rabbi-yishmael-b-elisha» e ↔ h) (y : test «rabbi-yishmael-b-elisha» f ↔ g) :
    test «rabbi-yishmael-b-elisha» (e ∨ f) ↔ h ∨ g := by
  simp [test] at * <;> grind

end Talmud.EntranceCriterion
