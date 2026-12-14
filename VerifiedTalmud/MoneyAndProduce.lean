import VerifiedTalmud.Catalog

namespace Talmud.MoneyAndProduce
open Catalog

/- SOURCE: Bava Metzia 49b:2.
MODELING: Compare the unqualified possession slogan with Shimon's restriction on the seller's advantage. -/

def slogan (sellerMoney : Prop) := sellerMoney

def reading (p : Person) (sellerMoney : Prop) (sellerGoods : Prop) := p=«shimon-bar-yochai» ∧ sellerMoney ∧ sellerGoods

theorem onlyContestedPlacement (sellerMoney : Prop) (sellerGoods : Prop) : ¬(slogan sellerMoney ↔ reading «shimon-bar-yochai» sellerMoney sellerGoods) ↔ sellerMoney ∧ ¬sellerGoods := by
  unfold slogan reading at *
  grind

theorem whenTransferMatters (sellerMoney : Prop) : ¬(reading «shimon-bar-yochai» sellerMoney True ↔ reading «shimon-bar-yochai» sellerMoney False) ↔ slogan sellerMoney := by
  unfold slogan reading at *
  grind

end Talmud.MoneyAndProduce
