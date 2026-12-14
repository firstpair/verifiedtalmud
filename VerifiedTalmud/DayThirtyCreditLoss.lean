import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 16b:1. Rabbi Eliezer distinguishes impurity on day thirty after completion from an explicit term of thirty full days.
MODEL: Compare the seven-day cancellation and loss of the full thirty. Treat the two figures as nominal cancellation amounts against a fixed budget, without computing the actual date of completion.
-/
namespace Talmud.DayThirtyCreditLoss
open Catalog

def test (v : Person) (f : Prop) (k : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (7≤k ∧ (f → 30≤k))

theorem criterion (k : Nat) :
    test «rabbi-eliezer-b-hyrcanus» False k ∧ ¬test «rabbi-eliezer-b-hyrcanus» True k ↔ 7≤k ∧ k<30 := by
  simp [test] at * <;> grind

theorem boundary (k x : Nat) (h : test «rabbi-eliezer-b-hyrcanus» False k) (q : ¬test «rabbi-eliezer-b-hyrcanus» True k) :
    (test «rabbi-eliezer-b-hyrcanus» True (k+x) ∧ ¬test «rabbi-eliezer-b-hyrcanus» True (k+(x-1))) ↔ (k-7)+x=23 := by
  simp [test] at * <;> grind

end Talmud.DayThirtyCreditLoss
