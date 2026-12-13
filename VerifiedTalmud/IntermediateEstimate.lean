import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 9:3:1-2. Rabbi Nehemiah gives the middle assessment precedence over the other two. The Sages favor the two matching estimates.
MODEL: Compare the middle vote and ordinary majority as abstract decision rules on three binary assessments.
-/
namespace Talmud.IntermediateEstimate
open Catalog

def test (v : Person) (middle : Prop) := v=«rabbi-nehemiyah» ∧ middle

theorem outvote (a b c : Prop) :
    ¬(test «rabbi-nehemiyah» b ↔ ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c))) ↔ (a ↔ c) ∧ ¬(a ↔ b) := by
  simp [test] at * <;> grind

theorem swing (a b c : Prop) (h : ¬(a ↔ c)) :
    test «rabbi-nehemiyah» b ↔ ((a ∧ b) ∨ (b ∧ c)) := by
  simp [test] at * <;> grind

end Talmud.IntermediateEstimate
