import VerifiedTalmud.Catalog

namespace Talmud.PaymentVesting
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:1:5.
MODELING: Combine Simeon’s two priority comparisons. Take both transitions as ending the father’s eligibility and count legal changes from their onset. -/

def father (p : Person) (hearing : Nat) (death : Nat) (adult : Nat) := p=«shimon-bar-yochai» ∧ hearing<death ∧ hearing<adult

theorem earliestBar (hearing : Nat) (death : Nat) (adult : Nat) : adult≤death → (father «shimon-bar-yochai» hearing death adult ↔ hearing<adult) := by
  unfold father at *
  grind

theorem transferStep (hearing : Nat) (death : Nat) (adult : Nat) : father «shimon-bar-yochai» hearing death adult ∧ ¬father «shimon-bar-yochai» (hearing+1) death adult ↔ hearing+1=min death adult := by
  unfold father at *
  grind

end Talmud.PaymentVesting
