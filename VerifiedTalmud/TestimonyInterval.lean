import VerifiedTalmud.Catalog

namespace Talmud.TestimonyInterval
open Catalog

/- SOURCE: Ketubot 33a:4–5.
MODELING: Use a hypothetical positive correction interval for Abaye's objection. Distinguish temporal completion in Rava's challenge from finality. No legal sufficiency of the suggestion is assumed. -/

def late (p : Person) (utterance : Nat) (notice : Nat) := p=rava ∧ utterance<notice

def window (p : Person) (utterance : Nat) (finality : Nat) (notice : Nat) := p=abaye ∧ utterance<notice ∧ notice≤finality

theorem overrunningTheInterval (utterance : Nat) (finality : Nat) (notice : Nat) : late rava utterance notice → (window abaye utterance finality notice ↔ notice-utterance≤finality-utterance) := by
  unfold late window at *
  grind

theorem existenceOfTheAlternative (utterance : Nat) (finality : Nat) : (∃ t : Nat, window abaye utterance finality t) ↔ utterance<finality := by
  unfold window
  constructor
  · grind
  · intro h; exact ⟨finality, by grind⟩

end Talmud.TestimonyInterval
