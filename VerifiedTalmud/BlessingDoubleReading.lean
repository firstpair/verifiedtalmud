import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 9b:7. The apparently adverse wishes about the table and the new year receive favorable readings.
MODEL: Compare the household-noise explanation and the absence of a new marriage year. Model the latter through survival of the spouse and no remarriage. These are sufficient readings, not general predictions.
-/
namespace Talmud.BlessingDoubleReading
open Catalog

def test (c s r : Prop) := c ∧ s ∧ ¬r

theorem criterion (c s r : Prop) :
    ¬test c s r ∧ test True s r ↔ ¬c ∧ s ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (c s : Prop) :
    test c s False ∨ test c s True ↔ c ∧ s := by
  simp [test] at * <;> grind

end Talmud.BlessingDoubleReading
