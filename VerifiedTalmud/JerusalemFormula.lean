import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 11a:4-6. The Gemara distinguishes two transmissions of Rabbi Yehuda on likening something to Jerusalem.
MODEL: Test the bare name and comparative phrase, excluding explicit reference to an offering.
-/
namespace Talmud.JerusalemFormula
open Catalog

def test (v : Person) (first comparative : Prop) := v=«rabbi-yehudah-b-ilai» ∧ first ∧ comparative

theorem separate (c : Prop) :
    ¬(test «rabbi-yehudah-b-ilai» True c ↔ test «rabbi-yehudah-b-ilai» False c) ↔ c := by
  simp [test] at * <;> grind

theorem linguistic (f : Prop) :
    (test «rabbi-yehudah-b-ilai» f True ∧ ¬test «rabbi-yehudah-b-ilai» f False) ↔ f := by
  simp [test] at * <;> grind

end Talmud.JerusalemFormula
