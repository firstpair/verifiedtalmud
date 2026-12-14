import VerifiedTalmud.Catalog

namespace Talmud.AwarenessSequence
open Catalog

/- SOURCE: Shevuot 4a:13.
MODELING: Use strict ordered observation times for Akiva's initial awareness, intervening lapse and renewed awareness. This checks the temporal requirement alone. -/

def pattern (p : Person) (onset : Nat) (lapse : Nat) (recovery : Nat) := p=Person.akiva ∧ onset<lapse ∧ lapse<recovery

theorem minimumDuration (onset : Nat) (lapse : Nat) (recovery : Nat) : pattern Person.akiva onset lapse recovery → onset+2≤recovery := by
  unfold pattern at *
  grind

theorem singleOpportunity (onset : Nat) (lapse : Nat) (recovery : Nat) : pattern Person.akiva onset lapse recovery → recovery=onset+2 → ∀ n : Nat, pattern Person.akiva onset n recovery ↔ n=onset+1 := by
  unfold pattern at *
  grind

end Talmud.AwarenessSequence
