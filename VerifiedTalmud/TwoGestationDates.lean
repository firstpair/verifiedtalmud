import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 18a:8. The discussion attributes the uncertain nine-month versus seven-month example to Rabbi Eliezer.
MODEL: Use exact whole-month alternatives as stated, without biological extrapolation.
-/
namespace Talmud.TwoGestationDates
open Catalog

def test (v : Person) (f s b : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (f+9=b ∧ s+7=b)

theorem criterion (f s b : Nat) (h : test «rabbi-eliezer-b-hyrcanus» f s b) :
    s=f+2 ∧ f<s := by
  simp [test] at * <;> grind

theorem boundary (f s : Nat) :
    (∃ b, test «rabbi-eliezer-b-hyrcanus» f s b) ↔ s=f+2 := by
  simp [test] <;> omega

end Talmud.TwoGestationDates
