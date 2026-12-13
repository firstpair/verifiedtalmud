import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 6:5:1. Abba Shaul permits renting out a poor person's pledge to reduce the debt.
MODEL: Track successive net rent credits capped at remaining principal. No inference about disposing of excess rent.
-/
namespace Talmud.PledgeIncome
open Catalog

def due (v : Person) (debt credit : Nat) :=
  if v = «abba-shaul» then debt - credit else debt

theorem combine (d a b : Nat) :
    due «abba-shaul» (due «abba-shaul» d a) b = due «abba-shaul» d (a+b) := by
  simp [due]
  omega

theorem finalCredit (d a b : Nat) :
    (0 < due «abba-shaul» d a ∧ due «abba-shaul» (due «abba-shaul» d a) b = 0) ↔
    a < d ∧ d ≤ a+b := by
  simp [due]
  omega

theorem paidDown (d a b : Nat) :
    d - due «abba-shaul» (due «abba-shaul» d a) b = min d (a+b) := by
  simp only [due, eq_self, ite_true]
  omega

end Talmud.PledgeIncome
