import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 25b:3. Abaye asks why leaving matters. Rava invokes obligatory Sabbath light to explain the concern about departure.
MODEL: Test the rationale assuming an unpleasant lamp can cause departure and departure defeats enjoyment of that lamp. This is one proposed ground only.
-/
namespace Talmud.UnpleasantLamp
open Catalog

def test (v : Person) (odor leaves duty : Prop) := v=«rava» ∧ odor ∧ leaves ∧ duty ∨ v=«abaye» ∧ odor ∧ leaves

theorem criterion (o l d : Prop) :
    test «abaye» o l d ∧ ¬test «rava» o l d ↔ o ∧ l ∧ ¬d := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (o l : Prop) :
    test «rava» o l True ↔ test «abaye» o l False := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.UnpleasantLamp
