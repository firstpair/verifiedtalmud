import VerifiedTalmud.Catalog

namespace Talmud.RootedOnion
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 1:3:12.
MODELING: Yohanan’s replanted onion once rooted. Count the full amount as original stock plus growth. No transfer to the disputed separated branch. -/

def whole (p : Person) (original : Nat) (growth : Nat) (basis : Nat) (rooted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ rooted ∧ basis=original+growth

theorem newGrowthContrast (original : Nat) (growth : Nat) (basis : Nat) (rooted : Prop) : whole «rabbi-yochanan-b-napacha» original growth basis rooted → (basis=growth ↔ original=0) := by
  unfold whole at *
  grind

theorem recoverStock (original : Nat) (growth : Nat) (basis : Nat) (rooted : Prop) : whole «rabbi-yochanan-b-napacha» original growth basis rooted → basis-growth=original := by
  unfold whole at *
  grind

end Talmud.RootedOnion
