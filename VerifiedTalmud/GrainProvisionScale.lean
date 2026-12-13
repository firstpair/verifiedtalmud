import VerifiedTalmud.Catalog

namespace Talmud.GrainProvisionScale
open Catalog

/- SOURCE: Ketubot 64b:3.
MODELING: Use the quoted minimum alternatives in kav for a fixed number of portions. The barley schedule is reported with Rabbi Yose's qualification about Rabbi Ishmael and locality. -/

def wheatFloor (portions : Nat) (wheat : Nat) := 2*portions≤wheat

def barleyFloor (p : Person) (portions : Nat) (barley : Nat) := p=«rabbi-yose-b-chalafta» ∧ 4*portions≤barley

theorem equivalentScaledStocks (portions : Nat) (wheat : Nat) : barleyFloor «rabbi-yose-b-chalafta» portions (2*wheat) ↔ wheatFloor portions wheat := by
  unfold wheatFloor barleyFloor at *
  grind

theorem equalStocks (portions : Nat) (wheat : Nat) (barley : Nat) : wheat=barley → (wheatFloor portions wheat ∧ ¬barleyFloor «rabbi-yose-b-chalafta» portions barley ↔ 2*portions≤wheat ∧ wheat<4*portions) := by
  unfold wheatFloor barleyFloor at *
  grind

end Talmud.GrainProvisionScale
