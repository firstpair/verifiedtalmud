import VerifiedTalmud.Catalog

namespace Talmud.CoWifeProposal
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:6:1–4.
MODELING: Two prospective hazards are entering levirate and proceeding without either levirate or release. Do not infer a verdict on descendants or an actual enactment. -/

def plan (p : Person) (release marry : Prop) :=
  p = «rabbi-yohanan-b-nuri» ∧ release ∧ ¬ marry

theorem uniqueEscape (r m : Prop) :
    plan «rabbi-yohanan-b-nuri» r m ↔ ¬ m ∧ ¬ (¬ r ∧ ¬ m) := by
  simp [plan]
  <;> grind

theorem cannotRewrite (r m : Nat → Prop) (start : Nat)
    (old : ∃ i, i < start ∧ m i)
    (prospective : ∀ i, start ≤ i → plan «rabbi-yohanan-b-nuri» (r i) (m i)) :
    (∃ i, ¬ plan «rabbi-yohanan-b-nuri» (r i) (m i)) ∧
    ∀ i, ¬ plan «rabbi-yohanan-b-nuri» (r i) (m i) → i < start := by
  obtain ⟨i,_,hi⟩ := old
  exact ⟨⟨i,fun h => h.2.2 hi⟩,fun j e => Nat.lt_of_not_le (fun h => e (prospective j h))⟩

end Talmud.CoWifeProposal
