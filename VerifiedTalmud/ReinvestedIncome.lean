import VerifiedTalmud.Catalog

namespace Talmud.ReinvestedIncome
open Catalog

/- SOURCE: Ketubot 83b:12–13.
MODELING: Judah’s fruits of fruits are possible if some first yield is retained. Assume reinvestment at a positive price in common units. -/

def reinvestedIncome (p : Person) (yielded : Nat) (spent : Nat) (price : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<price ∧ price≤yielded-spent)

theorem criterion (yielded : Nat) (spent : Nat) (price : Nat) : reinvestedIncome «rabbi-yehudah-b-ilai» yielded spent price ↔ 0<price ∧ spent+price≤yielded := by
  unfold reinvestedIncome at *
  grind

theorem consequence (yielded : Nat) (spent : Nat) (price : Nat) (h : reinvestedIncome «rabbi-yehudah-b-ilai» yielded spent price) : spent<yielded := by
  unfold reinvestedIncome at *
  grind

end Talmud.ReinvestedIncome
