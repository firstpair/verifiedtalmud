import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 47b:22. Rav Aḥa bar Yaakov interprets the lamb’s first year from birth instead of the public calendar.
MODEL: Use a fixed positive year length in elapsed days and birth within that year. Endpoints exclusive.
-/
namespace Talmud.LambPersonalYear
open Catalog

def test (v : Person) (length birth day : Nat) := v=«rav-aha-b-yaakov» ∧ birth<length ∧ birth≤day ∧ day<birth+length

theorem criterion (l b d : Nat) :
    test «rav-aha-b-yaakov» l b d ∧ l≤d ↔ b<l ∧ l≤d ∧ d-l<b := by
  simp [test] at * <;> grind

theorem boundary (l b : Nat) (h : b<l) :
    test «rav-aha-b-yaakov» l b l ↔ 0<b := by
  simp [test] at * <;> grind

end Talmud.LambPersonalYear
