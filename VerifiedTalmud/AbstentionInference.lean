import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 23b:2. Rabbi Shimon son of Rabbi argues from rewarded abstention under aversion to abstention under desire.
MODEL: Use a monotone implication for the two cases of actual restraint. No reward amount or converse is presumed.
-/
namespace Talmud.AbstentionInference
open Catalog

def test (v : Person) (a d s : Prop) := v=«rabbi-shimon-b-rabbi» ∧ ((a ∧ s → d))

theorem criterion (a d : Prop) :
    test «rabbi-shimon-b-rabbi» a d False ∧ ¬test «rabbi-shimon-b-rabbi» a d True ↔ a ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (a s : Prop) (q : a) :
    test «rabbi-shimon-b-rabbi» a True s ∧ (test «rabbi-shimon-b-rabbi» a False s ↔ ¬s) := by
  simp [test] at * <;> grind

end Talmud.AbstentionInference
