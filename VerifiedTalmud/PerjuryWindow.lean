import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 7:3:2. Rabbi Zeira infers disqualification independent of the court. The passage illustrates retroactive exclusion from testimony on the tenth to exposure on the fifteenth.
MODEL: Model the inference before its challenge concerning a single combined report. Use a half-open interval before the court finding.
-/
namespace Talmud.PerjuryWindow
open Catalog

def test (v : Person) (first finding day : Nat) := v=«rav-zera» ∧ first≤day ∧ day<finding

theorem extension (a b c d : Nat) (h : a≤b) :
    (test «rav-zera» a c d ∧ ¬test «rav-zera» a b d) ↔ b≤d ∧ d<c := by
  simp [test] at * <;> omega

theorem illustration (d : Nat) :
    test «rav-zera» 10 15 d ↔ 10≤d ∧ d-10<5 := by
  simp [test] at * <;> omega

end Talmud.PerjuryWindow
