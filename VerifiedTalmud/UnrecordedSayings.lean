import VerifiedTalmud.Catalog

namespace Talmud.UnrecordedSayings
open Catalog

/- SOURCE: Megillah 7a:11.
MODELING: Test the suggested selective recording explanation. Lost counts unrecorded sayings, not a claim about extant manuscripts. The second proof introduces a prohibition on addition independent of the count. -/

def selection (spoken : Nat) (recorded : Nat) (lost : Nat) := spoken=recorded+lost

theorem extraSpeech (spoken : Nat) (recorded : Nat) (lost : Nat) : selection spoken recorded lost → (recorded<spoken ↔ 0<lost) := by
  unfold selection at *
  grind

theorem indeterminacy (recorded : Nat) : ∀ n : Nat, ∃ s l : Nat, selection s recorded l ∧ n<l := by
  intro n
  exact ⟨recorded+(n+1), n+1, by unfold selection; omega⟩

end Talmud.UnrecordedSayings
