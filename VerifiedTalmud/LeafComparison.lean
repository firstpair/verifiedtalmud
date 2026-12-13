import VerifiedTalmud.Catalog

namespace Talmud.LeafComparison
open Catalog
set_option autoImplicit false

/- The objectors report visual similarity on both tests.
   The taste reply is represented as a third distinguishing feature. -/
def examplePair (speaker : Person) (fruit leaves taste separate : Prop) :=
  speaker = «rabbi-yonah» ∧ fruit ∧ leaves ∧ ¬taste ∧ separate

theorem visual_failure (f l t s : Prop) (h : examplePair «rabbi-yonah» f l t s) :
    ¬(f → ¬s) ∧ ¬(l → ¬s) ∧ ¬(f ∧ l → ¬s) := by
  unfold examplePair at h
  grind

theorem third_feature (f l t s : Prop) (h : examplePair «rabbi-yonah» f l t s) :
    (s ↔ ¬(f ∧ l ∧ t)) ∧ ¬(s ↔ ¬(f ∧ l)) := by
  unfold examplePair at h
  grind

theorem underdetermination :
    ∃ a b : Prop → Prop → Prop → Prop,
      a True True False ∧ b True True False ∧
      ¬(a False True True ↔ b False True True) := by
  exact ⟨fun f l t => ¬(f ∧ l ∧ t),fun _ _ t => ¬t,by simp⟩

end Talmud.LeafComparison
