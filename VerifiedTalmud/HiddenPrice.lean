import VerifiedTalmud.Catalog

namespace Talmud.HiddenPrice
open Catalog

/- SOURCE: Eruvin 27b:1–3.
MODELING: Model Abaye's oil-only challenge and the response about bundling. Price components are monetary and nonnegative. -/

def challenge (p : Person) (oil : Nat) (price : Nat) := p=abaye ∧ price=oil

def bundle (oil : Nat) (water : Nat) (salt : Nat) (price : Nat) := price=oil+water+salt

theorem extraCharge (oil : Nat) (water : Nat) (salt : Nat) (price : Nat) : bundle oil water salt price → (oil<price ↔ 0<water ∨ 0<salt) := by
  unfold bundle at *
  grind

theorem whatOilAloneExplains (oil : Nat) (water : Nat) (salt : Nat) (price : Nat) : bundle oil water salt price → (challenge abaye oil price ↔ water=0 ∧ salt=0) := by
  unfold challenge bundle at *
  grind

end Talmud.HiddenPrice
