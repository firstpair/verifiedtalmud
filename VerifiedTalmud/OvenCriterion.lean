import VerifiedTalmud.Catalog

namespace Talmud.OvenCriterion
open Catalog

/- SOURCE: Pesachim 37b:8.
MODELING: Rava’s explanation of Yehuda uses a single oven rather than a single baker. Model the number of distinct ovens for one batch and the quoted ten bakers. -/

def bread (p : Person) (ovens : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ovens=1

def single (bakers : Nat) := bakers=1

theorem singleBakerProxy (bakers : Nat) (ovens : Nat) : bread «rabbi-yehudah-b-ilai» ovens ∧ ¬single bakers ↔ ovens=1 ∧ bakers≠1 := by
  unfold bread single at *
  grind

theorem quotedConfiguration  : bread «rabbi-yehudah-b-ilai» 1 ∧ ¬single 10 ∧ ¬bread «rabbi-yehudah-b-ilai» 2 := by
  unfold bread single at *
  grind

end Talmud.OvenCriterion
