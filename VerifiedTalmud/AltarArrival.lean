import VerifiedTalmud.Catalog

namespace Talmud.AltarArrival
open Catalog

/- SOURCE: Menachot 57a:13–14.
MODELING: Interpret Mari’s alternatives as ending coverage upon arrival or only at final completion. Assume the stages are ordered. Do not resolve the dilemma. -/

def early (p : Person) (arrival : Nat) (time : Nat) := p=«rav-mari» ∧ time<arrival

def late (p : Person) (completion : Nat) (time : Nat) := p=«rav-mari» ∧ time<completion

theorem exactDisputedPeriod (arrival : Nat) (completion : Nat) (time : Nat) : arrival≤completion → (¬(early «rav-mari» arrival time ↔ late «rav-mari» completion time) ↔ arrival≤time ∧ time<completion) := by
  unfold early late at *
  grind

theorem coincidentThresholds (arrival : Nat) (completion : Nat) : arrival≤completion → ((∀ t : Nat, early «rav-mari» arrival t ↔ late «rav-mari» completion t) ↔ arrival=completion) := by
  unfold early late
  intro h
  constructor
  · intro g
    specialize g arrival
    grind
  · grind

end Talmud.AltarArrival
