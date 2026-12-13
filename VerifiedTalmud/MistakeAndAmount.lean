import VerifiedTalmud.Catalog

namespace Talmud.MistakeAndAmount
open Catalog

/- SOURCE: Ketubot 11b:12–15.
MODELING: Compare the proposed partial and total readings of mistaken transaction in the dispute over the two-hundred contract. Keep Rava's reclassification of the distinct wood-injury case separate from total cancellation. -/

def partialLoss (p : Person) (award : Nat) := p=«rav-sheshet» ∧ award=100

def totalLoss (p : Person) (award : Nat) := p=rava ∧ award=0

def balance (award : Nat) (reduction : Nat) := award+reduction=200

theorem financialDistinction (award : Nat) (reduction : Nat) : balance award reduction → (partialLoss «rav-sheshet» award ∨ totalLoss rava award) → (0<award ↔ reduction=100) := by
  unfold partialLoss totalLoss balance at *
  grind

theorem oneHundredIsNotTotalCancellation (award : Nat) (reduction : Nat) : balance award reduction → award=100 → partialLoss «rav-sheshet» award ∧ ¬totalLoss rava award ∧ 0<reduction := by
  unfold partialLoss totalLoss balance at *
  grind

end Talmud.MistakeAndAmount
