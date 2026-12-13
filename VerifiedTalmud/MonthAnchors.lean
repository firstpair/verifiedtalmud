import VerifiedTalmud.Catalog
/-! Rosh Hashanah 7a:8–9. Use a common year of twelve months.
A proposed first month is a zero-based offset from Nisan. The attested
number for each month constrains that offset by modular arithmetic. -/
namespace Talmud.MonthAnchors
open Catalog

def evidence (p : Person) (start : Nat) :=
  start < 12 ∧ ((p = «rav-aha-b-yaakov» ∧ (start + 2) % 12 = 2) ∨
  (p = «rav-ashi» ∧ (start + 11) % 12 = 11))
theorem sivan (s : Nat) : evidence «rav-aha-b-yaakov» s ↔ s = 0 := by
  simp [evidence,show «rav-aha-b-yaakov» ≠ «rav-ashi» by decide]
  omega
theorem adar (s : Nat) : evidence «rav-ashi» s ↔ s = 0 := by
  simp [evidence,show «rav-ashi» ≠ «rav-aha-b-yaakov» by decide]
  omega
theorem independent (s : Nat) : evidence «rav-aha-b-yaakov» s ↔ evidence «rav-ashi» s := by rw [sivan,adar]
theorem agreement (s t : Nat) (h : evidence «rav-aha-b-yaakov» s) (k : evidence «rav-ashi» t) : s=t :=
  ((sivan _).mp h).trans ((adar _).mp k).symm

end Talmud.MonthAnchors
