import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:2:6. Rav Naḥman bar Yaakov places the Persian observance on the second of Adar and the Median on the twentieth.
MODEL: Assume the same month and symmetric windows of whole days around each anchor.
-/
namespace Talmud.RegionalNewYear
open Catalog

def test (v : Person) (radius day : Nat) := v=«rav-nachman-b-yaakov» ∧ day≤2+radius ∧ 2≤day+radius ∧ day≤20+radius ∧ 20≤day+radius

theorem criterion (r : Nat) :
    (∃ d, test «rav-nachman-b-yaakov» r d) ↔ 9≤r := by
  constructor
  · rintro ⟨d,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨11,by simp [test] <;> omega⟩

theorem boundary (d : Nat) :
    test «rav-nachman-b-yaakov» 9 d ↔ d=11 := by
  simp [test] at * <;> grind

end Talmud.RegionalNewYear
