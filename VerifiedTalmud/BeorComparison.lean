import VerifiedTalmud.Catalog

namespace Talmud.BeorComparison
open Catalog

/- SOURCE: Sanhedrin 105a:9.
MODELING: Yohanan separates generational priority from prophetic superiority. Larger order means later birth, larger rank greater prophetic standing. -/

def lineage (fatherOrder : Nat) (sonOrder : Nat) := fatherOrder<sonOrder

def reading (p : Person) (fatherRank : Nat) (sonRank : Nat) := p=«balaam» ∧ fatherRank<sonRank

def reversal (fatherRank : Nat) (sonRank : Nat) := sonRank≤fatherRank

theorem twoOrders (fatherRank : Nat) (sonRank : Nat) (fatherOrder : Nat) (sonOrder : Nat) : lineage fatherOrder sonOrder → reading «balaam» fatherRank sonRank → ¬(fatherOrder<sonOrder → reversal fatherRank sonRank) := by
  unfold lineage reading reversal at *
  grind

theorem rankIntermediary (fatherRank : Nat) (sonRank : Nat) (middle : Nat) : fatherRank≤middle → middle<sonRank → reading «balaam» fatherRank sonRank := by
  unfold reading at *
  grind

end Talmud.BeorComparison
