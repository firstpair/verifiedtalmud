import VerifiedTalmud.Catalog

namespace Talmud.GlueInventory
open Catalog

/- SOURCE: Pesachim 42b:18–19.
MODELING: Count the four general items and three craft items with the glue used by scribes and shoemakers counted once in the craft list. Shared counts the entry lost by reclassification. -/

def listRule (ordinary : Nat) (craft : Nat) (shared : Nat) (total : Nat) := ordinary=4 ∧ craft=3 ∧ shared=1 ∧ total=ordinary+craft

theorem doubleCounting (ordinary : Nat) (craft : Nat) (shared : Nat) (total : Nat) : listRule ordinary craft shared total → ordinary+craft+shared=8 ∧ total=7 := by
  unfold listRule at *
  grind

theorem reclassificationCost (ordinary : Nat) (craft : Nat) (shared : Nat) (total : Nat) : listRule ordinary craft shared total → ordinary+shared+(craft-shared)=total ∧ craft-shared=2 := by
  unfold listRule at *
  grind

end Talmud.GlueInventory
