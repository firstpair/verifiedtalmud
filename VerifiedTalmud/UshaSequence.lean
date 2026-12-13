import VerifiedTalmud.Catalog

namespace Talmud.UshaSequence
open Catalog

/- SOURCE: Bava Kamma 88b:16.
MODELING: Restrict Yose ben Hanina’s report to a sale before her death, with the husband still alive at repossession. Use ordered ticks. -/

def recovery (p : Person) (sale : Nat) (death : Nat) (husband : Nat) (query : Nat) := p=«rabbi-yose-b-chanina» ∧ sale<death ∧ death≤query ∧ query<husband

theorem necessaryPriority (sale : Nat) (death : Nat) (husband : Nat) (query : Nat) : recovery «rabbi-yose-b-chanina» sale death husband query → sale<husband ∧ death<husband := by
  unfold recovery at *
  grind

theorem firstAvailable (sale : Nat) (death : Nat) (husband : Nat) : (∃ t : Nat, recovery «rabbi-yose-b-chanina» sale death husband t) ↔ sale<death ∧ death<husband := by
  unfold recovery
  constructor
  · rintro ⟨t,h⟩; grind
  · intro h; exact ⟨death, by grind⟩

end Talmud.UshaSequence
