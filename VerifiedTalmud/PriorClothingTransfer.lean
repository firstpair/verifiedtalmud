import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 102b:10-14. Rabbi Abba’s revised account treats family clothing as already transferred instead of relying on presumed intent.
MODEL: Compare exclusion by absent intention with exclusion by prior transfer even in compulsory collection. Only these grounds are modeled.
-/
namespace Talmud.PriorClothingTransfer
open Catalog

def test (v : Person) (r i t c : Prop) := v=«rabbi-abba» ∧ (((r ∧ t) ∨ (¬r ∧ ¬i ∧ ¬c)))

theorem criterion (i t : Prop) :
    test «rabbi-abba» True i t True ∧ ¬test «rabbi-abba» False i t True ↔ t := by
  simp [test] at * <;> grind

theorem boundary (i t : Prop) :
    test «rabbi-abba» False i t False ∧ ¬test «rabbi-abba» True i t False ↔ ¬i ∧ ¬t := by
  simp [test] at * <;> grind

end Talmud.PriorClothingTransfer
