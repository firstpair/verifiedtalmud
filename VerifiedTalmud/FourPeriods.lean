import VerifiedTalmud.Catalog
/-! 64b:12–13. ACCOUNTING Model one daytime occasion for each period charged, up to four. Count remaining nights before the calendar deadline. -/
namespace Talmud.FourPeriods
open Catalog

def balance (p : Person) (days : Nat) := if p = «rav» then 4 else 4-days

theorem lost (d : Nat) (h : d ≤ 4) :
    balance «levi-b-sisi» d + d = balance «rav» d := by
  have e : «levi-b-sisi» ≠ «rav» := by decide
  simp [balance,e]; omega

theorem agree (d : Nat) : balance «levi-b-sisi» d = balance «rav» d ↔ d = 0 := by
  have e : «levi-b-sisi» ≠ «rav» := by decide
  simp [balance,e]; omega

end Talmud.FourPeriods
