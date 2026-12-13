import VerifiedTalmud.Catalog

namespace Talmud.ReturningRemnants
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:12.
MODELING: Read the egg measure subject to the subsequent distinctions for purity and definite tithe, counting positive amounts only. -/

def returnDue (amount : Nat) (threshold : Nat) (pure : Prop) (definite : Prop) := 0<amount ∧ (definite ∨ pure ∨ threshold≤amount)

theorem failureClass (amount : Nat) (threshold : Nat) (pure : Prop) (definite : Prop) : 0<amount → (¬returnDue amount threshold pure definite ↔ ¬definite ∧ ¬pure ∧ amount<threshold) := by
  unfold returnDue at *
  grind

theorem crossingByOne (amount : Nat) (threshold : Nat) (pure : Prop) (definite : Prop) : 0<amount → ¬returnDue amount threshold pure definite → (returnDue (amount+1) threshold pure definite ↔ amount+1=threshold) := by
  unfold returnDue at *
  grind

end Talmud.ReturningRemnants
