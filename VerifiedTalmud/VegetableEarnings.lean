import VerifiedTalmud.Catalog

namespace Talmud.VegetableEarnings
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 7:1:17.
MODELING: Compare the shopkeeper’s eligible components with pricing based also on Sabbatical vegetables. Values are additive. Separate the closing case of fried food. -/

def permitted (wine : Nat) (oil : Nat) (idle : Nat) (baseValue : Nat) := baseValue=wine+oil+idle

def inclusive (wine : Nat) (oil : Nat) (idle : Nat) (produce : Nat) (baseValue : Nat) := baseValue=wine+oil+idle+produce

theorem prohibitedComponent (wine : Nat) (oil : Nat) (idle : Nat) (produce : Nat) (baseValue : Nat) : permitted wine oil idle baseValue → (inclusive wine oil idle produce baseValue ↔ produce=0) := by
  unfold permitted inclusive at *
  grind

theorem recoveringTime (wine : Nat) (oil : Nat) (idle : Nat) (baseValue : Nat) : permitted wine oil idle baseValue → baseValue-wine-oil=idle ∧ (baseValue>wine+oil ↔ 0<idle) := by
  unfold permitted at *
  grind

end Talmud.VegetableEarnings
