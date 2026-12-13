import VerifiedTalmud.Catalog

namespace Talmud.AssessmentTriples
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 3:10:1.
MODELING: Treat the anonymous opening clause as a condition on numbers. Distinguish the nominal forty from a literal divisible count. No conversion convention is imported. The two later reassessments close the case. -/

def admissible (n : Nat) := n%3=0
def closes (initial later : Nat) := (initial=40 ∧ later<40) ∨ (initial=18 ∧ later=40)

theorem largest : admissible 39 ∧ ¬admissible 40 ∧ ∀ n, admissible n → n≤40 → n≤39 := by
  refine ⟨by unfold admissible; decide, by unfold admissible; decide, ?_⟩
  intro n h hn
  unfold admissible at h
  omega

theorem directions : (∃ a b, closes a b ∧ a<b) ∧ (∃ a b, closes a b ∧ b<a) := by
  exact ⟨⟨18,40,by unfold closes; decide⟩,⟨40,18,by unfold closes; decide⟩⟩

end Talmud.AssessmentTriples
