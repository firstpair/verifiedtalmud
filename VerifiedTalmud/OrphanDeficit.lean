import VerifiedTalmud.Catalog

namespace Talmud.OrphanDeficit
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 6:5:1–3.
MODELING: Model the borrowing reading aligned with Zeira. Assume expenditure toward the minimum comes from available funds and loans, without setting an upper limit. -/

def orphanDeficit (p : Person) (wallet : Nat) (loan : Nat) := p=«rav-zera» ∧ (50≤wallet+loan)

theorem criterion (wallet : Nat) (loan : Nat) : orphanDeficit «rav-zera» wallet loan ↔ 50-wallet≤loan := by
  unfold orphanDeficit at *
  grind

theorem consequence (wallet : Nat) (loan : Nat) (h : orphanDeficit «rav-zera» wallet loan) (r : Nat) (k : r≤wallet) : orphanDeficit «rav-zera» (wallet-r) loan ↔ r≤wallet+loan-50 := by
  unfold orphanDeficit at *
  grind

end Talmud.OrphanDeficit
