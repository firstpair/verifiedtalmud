import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 73b:1. Rav Mari bar Rachel waits the standard twelve months before offering rent.
MODEL: Test his stated nonremoval interval from the mortgage start, measured in whole months. The offer is not treated as a final obligation.
-/
namespace Talmud.MariMortgageInterval
open Catalog

def test (v : Person) (m t : Nat) := v=«rav-mari-b-rachel» ∧ (m≤t ∧ t<m+12)

theorem criterion (m t : Nat) (h : test «rav-mari-b-rachel» m t) :
    test «rav-mari-b-rachel» m (t+1) ↔ t-m<11 := by
  simp [test] at * <;> grind

theorem boundary (m t k : Nat) (h : test «rav-mari-b-rachel» m t) :
    ¬test «rav-mari-b-rachel» m (t+k) ↔ 12-(t-m)≤k := by
  simp [test] at * <;> grind

end Talmud.MariMortgageInterval
