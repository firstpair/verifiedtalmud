import VerifiedTalmud.Catalog
/-! 34a:14–18. ACCOUNTING The carcass is worth fifty at assessment. Separate the initial calculation from Rava’s suggested later depreciation. -/
namespace Talmud.OxSettlement
open Catalog

def initial (p : Person) (n : Nat) :=
  (p = «rabbi-yehudah-b-ilai» ∧ 2*n = 200+50) ∨ (p = «rabbi-meir» ∧ 2*(n-50) = 200-50)
def afterLoss (p : Person) (halfLoss : Nat) :=
  if p = «rabbi-meir» then 125 - 2*halfLoss else 125 - halfLoss

theorem same (n : Nat) : (initial «rabbi-yehudah-b-ilai» n ∧ initial «rabbi-meir» n) ↔ n = 125 := by
  have e : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [initial,e,Ne.symm e]; omega

theorem later (h : Nat) (k : 2*h ≤ 50) : afterLoss «rabbi-meir» h + h = afterLoss «rabbi-yehudah-b-ilai» h := by
  have e : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [afterLoss,e]; omega

end Talmud.OxSettlement
