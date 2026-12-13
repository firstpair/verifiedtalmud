import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 3:4:2. Zeira transmits Resh Lakish’s reading of completion-day impurity and the discussion distinguishes counting the seventh day.
MODEL: Compare the two credit conventions raised in the ensuing analysis, not personal rulings on that question. Hold the proposed thirty-day count constant.
-/
namespace Talmud.NazirSeventhCredit
open Catalog

def test (v w : Person) (c : Prop) (t : Nat) := v=«rav-zera» ∧ w=«rabbi-shimon-b-lakish» ∧ ((c ∧ 36≤t) ∨ (¬c ∧ 37≤t))

theorem criterion (t : Nat) :
    test «rav-zera» «rabbi-shimon-b-lakish» True t ∧ ¬test «rav-zera» «rabbi-shimon-b-lakish» False t ↔ t=36 := by
  simp [test,«rav-zera»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (t : Nat) :
    test «rav-zera» «rabbi-shimon-b-lakish» True t ↔ test «rav-zera» «rabbi-shimon-b-lakish» False (t+1) := by
  simp [test,«rav-zera»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.NazirSeventhCredit
