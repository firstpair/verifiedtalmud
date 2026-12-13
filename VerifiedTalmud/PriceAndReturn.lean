import VerifiedTalmud.Catalog

namespace Talmud.PriceAndReturn
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 3:1:11.
MODELING: Compare Jonah's price trigger with a delay until return is impossible. Treat fixed as the transition to tevel, not actual consumption. -/

def immediate (p : Person) (price : Prop) (fixed : Prop) := p=«rabbi-yonah» ∧ (fixed ↔ price)

def delayed (p : Person) (price : Prop) (returnable : Prop) (fixed : Prop) := p=«rabbi-yonah» ∧ (fixed ↔ price ∧ ¬returnable)

theorem discriminatingStage (price : Prop) (returnable : Prop) (fixed : Prop) : ¬(immediate «rabbi-yonah» price fixed ↔ delayed «rabbi-yonah» price returnable fixed) ↔ price ∧ returnable := by
  unfold immediate delayed at *
  grind

theorem laterConvergence (price : Prop) : price → immediate «rabbi-yonah» price True ∧ delayed «rabbi-yonah» price False True ∧ ¬delayed «rabbi-yonah» price True True := by
  unfold immediate delayed at *
  grind

end Talmud.PriceAndReturn
