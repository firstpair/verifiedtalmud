import VerifiedTalmud.Catalog

namespace Talmud.AgioAccounts
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 1:4:10.
MODELING: Compare Meir and Ben Azzai under exclusive allocation of the same agios. Zero means no collection. -/

def first (p : Person) (collected : Nat) (shekels : Nat) (fees : Nat) := p=«rabbi-meir» ∧ shekels=collected ∧ fees=0

def second (p : Person) (collected : Nat) (shekels : Nat) (fees : Nat) := p=«shimon-b-azzai» ∧ fees=collected ∧ shekels=0

theorem conservation (collected : Nat) (shekels : Nat) (fees : Nat) : first «rabbi-meir» collected shekels fees ∨ second «shimon-b-azzai» collected shekels fees → shekels+fees=collected := by
  unfold first second at *
  grind

theorem distinguishableAllocation (collected : Nat) (shekels : Nat) (fees : Nat) : first «rabbi-meir» collected shekels fees ∧ second «shimon-b-azzai» collected shekels fees ↔ collected=0 ∧ shekels=0 ∧ fees=0 := by
  unfold first second at *
  grind

end Talmud.AgioAccounts
