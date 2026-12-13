import VerifiedTalmud.Catalog

namespace Talmud.CaskRecovery
open Catalog

/- SOURCE: Bava Metzia 38b:2.
MODELING: Ashi distinguishes the spoiled contents from value protected in the containers. Model equal content value and nonnegative net cask recovery after costs. -/

def ledger (p : Person) (sale : Nat) (cost : Nat) (net : Nat) := p=«rav-ashi» ∧ net+cost=sale

theorem positiveRemedy (retained : Nat) (sale : Nat) (cost : Nat) (net : Nat) : ledger «rav-ashi» sale cost net → (retained<net ↔ retained+cost<sale) := by
  unfold ledger at *
  grind

theorem exactGain (retained : Nat) (sale : Nat) (cost : Nat) (net : Nat) : ledger «rav-ashi» sale cost net → net-retained=sale-(retained+cost) := by
  unfold ledger at *
  grind

end Talmud.CaskRecovery
