import VerifiedTalmud.Catalog

namespace Talmud.ColdBaths
open Catalog

/- SOURCE: Taanit 13a:2–13.
MODELING: Compare Hisda’s report with Rava’s closing statement only for a private mourner on days one through seven. No ruling on other fasts or the objection continuing on the next page is inferred. -/

def coldDays (p : Person) (n : Nat) := if p=rava then min n 7 else 0

theorem difference (n : Nat) : coldDays rava n - coldDays «rav-chisda» n = min 7 n := by
  have h : «rav-chisda» ≠ rava := by decide
  simp [coldDays,h] <;> omega

theorem step (n : Nat) : coldDays rava (n+1) - coldDays «rav-chisda» (n+1) > coldDays rava n - coldDays «rav-chisda» n ↔ n<7 := by
  rw [difference,difference]; omega

end Talmud.ColdBaths
