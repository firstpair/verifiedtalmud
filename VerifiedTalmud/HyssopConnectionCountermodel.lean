import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 37a:7-9. Rava and Rabbah disagree over taking through a cloth, and the attached extension challenges the analogy.
MODEL: A connected extension can count as part of the object under the suggested countermodel. Use this concession to test the proof, without attributing it directly to Rabbah.
-/
namespace Talmud.HyssopConnectionCountermodel
open Catalog

def test (v : Person) (d c : Prop) := (v=«rabbah-b-nachmani» ∧ (d ∨ c)) ∨ v=«rava»

theorem criterion (d c : Prop) :
    test «rava» d c ∧ ¬test «rabbah-b-nachmani» d c ↔ ¬d ∧ ¬c := by
  simp [test,«rava»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (d : Prop) :
    (test «rava» d True ↔ test «rabbah-b-nachmani» d True) ∧ (test «rabbah-b-nachmani» d False ↔ d) := by
  simp [test,«rava»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.HyssopConnectionCountermodel
