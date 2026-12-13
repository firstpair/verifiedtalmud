import VerifiedTalmud.Catalog

namespace Talmud.RetrospectiveBoundary
open Catalog

/- SOURCE: Niddah 15a:15.
MODELING: Compare Reish Lakish's retrospective and Rabbi Yohanan's prospective readings with a parameter for the earlier endpoint. Count ticks inclusively from each beginning. -/

def prior (p : Person) (earliest : Nat) (time : Nat) := p=«rabbi-shimon-b-lakish» ∧ earliest≤time

def current (p : Person) (discovery : Nat) (time : Nat) := p=«rabbi-yochanan-b-napacha» ∧ discovery≤time

theorem affectedBand (earliest : Nat) (discovery : Nat) (time : Nat) : earliest≤discovery → (¬(prior «rabbi-shimon-b-lakish» earliest time ↔ current «rabbi-yochanan-b-napacha» discovery time) ↔ earliest≤time ∧ time<discovery) := by
  unfold prior current at *
  grind

theorem firstPointTest (earliest : Nat) (discovery : Nat) (time : Nat) : earliest≤discovery → current «rabbi-yochanan-b-napacha» discovery earliest → earliest=discovery ∧ (prior «rabbi-shimon-b-lakish» earliest time ↔ current «rabbi-yochanan-b-napacha» discovery time) := by
  unfold prior current at *
  grind

end Talmud.RetrospectiveBoundary
