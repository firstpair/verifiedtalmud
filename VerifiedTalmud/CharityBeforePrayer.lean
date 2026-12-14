import VerifiedTalmud.Catalog

namespace Talmud.CharityBeforePrayer
open Catalog

/- SOURCE: Bava Batra 10a:14.
MODELING: Use strict temporal precedence in Elazar’s practice, not a prerequisite for valid prayer. A delay affects only the donation unless stated. -/

def sequence (p : Person) (gift : Nat) (prayer : Nat) := p=«rabbi-elazar-b-pedat» ∧ gift<prayer

theorem lastPermissibleDelay (gift : Nat) (prayer : Nat) (delay : Nat) : sequence «rabbi-elazar-b-pedat» gift prayer → (sequence «rabbi-elazar-b-pedat» (gift+delay) prayer ↔ delay<prayer-gift) := by
  unfold sequence at *
  grind

theorem restoringOrder (gift : Nat) (prayer : Nat) (delay : Nat) : sequence «rabbi-elazar-b-pedat» gift prayer → prayer≤gift+delay → ∀ n : Nat, sequence «rabbi-elazar-b-pedat» (gift+delay) (prayer+n) ↔ gift+delay-prayer<n := by
  unfold sequence at *
  grind

end Talmud.CharityBeforePrayer
