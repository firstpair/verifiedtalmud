import VerifiedTalmud.Catalog

namespace Talmud.ElderPanelDerivation
open Catalog

/- SOURCE: Sotah 44b:15–17.
MODELING: Count the plural elders as two. Rabbi Yehuda counts the judges as another pair, Rabbi Shimon uses the term to select judges. Both add one to avoid an even panel. -/

def yehuda (p : Person) (elders : Nat) (judges : Nat) (large : Nat) := p=«rabbi-yehudah-b-ilai» ∧ elders=2 ∧ judges=2 ∧ large=elders+judges+1

def shimon (p : Person) (elders : Nat) (small : Nat) := p=«shimon-bar-yochai» ∧ elders=2 ∧ small=elders+1

theorem additionalPair (elders : Nat) (judges : Nat) (large : Nat) (small : Nat) : yehuda «rabbi-yehudah-b-ilai» elders judges large → shimon «shimon-bar-yochai» elders small → large=small+judges ∧ large=5 ∧ small=3 := by
  unfold yehuda shimon at *
  grind

theorem majorityCost (elders : Nat) (judges : Nat) (large : Nat) (small : Nat) : yehuda «rabbi-yehudah-b-ilai» elders judges large → shimon «shimon-bar-yochai» elders small → 2*(small-1)≤large ∧ large<2*small ∧ small<2*(small-1) := by
  unfold yehuda shimon at *
  grind

end Talmud.ElderPanelDerivation
