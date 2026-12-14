import VerifiedTalmud.Catalog

namespace Talmud.EntireKernel
open Catalog

/- SOURCE: Makkot 13a:13.
MODELING: Compare Shimon’s positive amount with the olive threshold and a hypothetical extension of the whole-creature answer to whole grains. Do not attribute that extension to the Sages. -/

def anyAmount (p : Person) (amount : Nat) := p=«shimon-bar-yochai» ∧ amount>0

def extended (amount : Nat) (olive : Nat) (whole : Prop) := olive≤amount ∨ (amount>0 ∧ whole)

theorem remainingDifference (amount : Nat) (olive : Nat) (whole : Prop) : 0<olive → (¬(anyAmount «shimon-bar-yochai» amount ↔ extended amount olive whole) ↔ 0<amount ∧ amount<olive ∧ ¬whole) := by
  unfold anyAmount extended at *
  grind

theorem impactOfCompleteness (amount : Nat) (olive : Nat) (whole : Prop) : ¬(extended amount olive whole ↔ extended amount olive (¬whole)) ↔ 0<amount ∧ amount<olive := by
  unfold extended at *
  grind

end Talmud.EntireKernel
