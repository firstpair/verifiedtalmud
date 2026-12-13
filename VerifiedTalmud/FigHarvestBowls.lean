import VerifiedTalmud.Catalog

namespace Talmud.FigHarvestBowls
open Catalog

/- SOURCE: Berakhot 44a:5.
MODELING: Use Rav Dimi's reported weekly total for Yannai's city as a narrative quantity. Test equal whole-bowl allocation without asserting any historical number of workers. -/

def report (p : Person) (workers : Nat) (portion : Nat) (leftover : Nat) := p=«yannai» ∧ workers*portion+leftover=600000 ∧ 0<workers ∧ leftover<workers

theorem halfMillionWorkers (portion : Nat) (leftover : Nat) : report «yannai» 500000 portion leftover → portion=1 ∧ leftover=100000 := by
  unfold report at *
  grind

theorem limitForDoublePortions (workers : Nat) (leftover : Nat) : report «yannai» workers 2 leftover → workers≤300000 ∧ (workers=300000 ↔ leftover=0) := by
  unfold report at *
  grind

end Talmud.FigHarvestBowls
