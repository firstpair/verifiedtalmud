import VerifiedTalmud.Catalog

namespace Talmud.FourHundredBarrels
open Catalog

/- SOURCE: Berakhot 5b:17–20.
MODELING: Compare the two reported recoveries of the four hundred barrels belonging to Huna. Assume all retained and valued at a uniform price in integer units. Distinguish the substances even where the totals coincide. -/

def restoration (p : Person) (winePrice : Nat) (realized : Nat) := p=«rav-huna» ∧ realized=400*winePrice

def sale (p : Person) (vinegarPrice : Nat) (realized : Nat) := p=«rav-huna» ∧ realized=400*vinegarPrice

theorem equivalentRecovery (winePrice : Nat) (vinegarPrice : Nat) (realized : Nat) : sale «rav-huna» vinegarPrice realized → (restoration «rav-huna» winePrice realized ↔ winePrice=vinegarPrice) := by
  unfold restoration sale at *
  grind

theorem oneUnitMatters (winePrice : Nat) (vinegarPrice : Nat) (realized : Nat) : sale «rav-huna» vinegarPrice realized → vinegarPrice<winePrice → realized+400≤400*winePrice := by
  unfold sale at *
  grind

end Talmud.FourHundredBarrels
