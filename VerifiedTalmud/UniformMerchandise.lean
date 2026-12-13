import VerifiedTalmud.Catalog

namespace Talmud.UniformMerchandise
open Catalog

/- SOURCE: Bava Metzia 51b:8.
MODELING: For a fixed lot, cost inputs denote full faith-based charges. Compare the proscribed mixed price with the two uniform totals. -/

def uniform (cheapCost : Nat) (fineCost : Nat) (cheapMarket : Nat) (fineMarket : Nat) (total : Nat) := total=cheapCost+fineCost ∨ total=cheapMarket+fineMarket

def mixed (cheapCost : Nat) (fineMarket : Nat) (total : Nat) := total=cheapCost+fineMarket

theorem detectableMixing (cheapCost : Nat) (fineCost : Nat) (cheapMarket : Nat) (fineMarket : Nat) (total : Nat) : mixed cheapCost fineMarket total → (uniform cheapCost fineCost cheapMarket fineMarket total ↔ cheapCost=cheapMarket ∨ fineCost=fineMarket) := by
  unfold uniform mixed at *
  grind

theorem gainOnBothMethods (cheapCost : Nat) (fineCost : Nat) (cheapMarket : Nat) (fineMarket : Nat) (total : Nat) : mixed cheapCost fineMarket total → (cheapCost+fineCost<total ∧ cheapMarket+fineMarket<total ↔ cheapMarket<cheapCost ∧ fineCost<fineMarket) := by
  unfold mixed at *
  grind

end Talmud.UniformMerchandise
