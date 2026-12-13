import VerifiedTalmud.Catalog

namespace Talmud.InexpensivePurchases
open Catalog

/- SOURCE: Sanhedrin 70a:6–7.
MODELING: Combine Huna's two necessary tests under the closing interpretation of raw as incomplete preparation. Treat the two purchases as distinct, without inferring sufficiency for liability. -/

def price (p : Person) (cheapMeat : Prop) (cheapWine : Prop) := p=«rav-huna» ∧ cheapMeat ∧ cheapWine

def form (p : Person) (partCooked : Prop) (partDiluted : Prop) := p=«rav-huna» ∧ partCooked ∧ partDiluted

theorem priceAloneFallsShort (cheapMeat : Prop) (cheapWine : Prop) (partCooked : Prop) (partDiluted : Prop) : price «rav-huna» cheapMeat cheapWine ∧ ¬(price «rav-huna» cheapMeat cheapWine ∧ form «rav-huna» partCooked partDiluted) ↔ cheapMeat ∧ cheapWine ∧ (¬partCooked ∨ ¬partDiluted) := by
  unfold price form at *
  grind

theorem whenOneChangeMatters (cheapMeat : Prop) (partCooked : Prop) (partDiluted : Prop) : ¬((price «rav-huna» cheapMeat True ∧ form «rav-huna» partCooked partDiluted) ↔ (price «rav-huna» cheapMeat False ∧ form «rav-huna» partCooked partDiluted)) ↔ cheapMeat ∧ partCooked ∧ partDiluted := by
  unfold price form at *
  grind

end Talmud.InexpensivePurchases
