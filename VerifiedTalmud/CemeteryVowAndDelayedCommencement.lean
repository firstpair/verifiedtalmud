import VerifiedTalmud.Catalog
/-! 4a:1. Use the aligned explanation of the cemetery vow. Model departure and purification as necessary steps, without deciding when delay becomes culpable. Compare the two departure states holding the purification flag fixed. This is a logical dependency test, not a chronology of purification. -/
namespace Talmud.CemeteryVowAndDelayedCommencement
open Catalog

def words : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "כגון", "דנדר", "והוא", "בבית", "הקברות"]

abbrev readyToCount (left purified : Bool) := left && purified

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 0).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (l p : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 10 = ["רב", "אחא", "בר", "יעקב", "אמר", "כגון", "דנדר", "והוא", "בבית", "הקברות"]) ∧
    (readyToCount l p = false ↔ l = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 6).take 4 = ["דנדר", "והוא", "בבית", "הקברות"]) ∧
    (readyToCount true p ≠ readyToCount false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CemeteryVowAndDelayedCommencement
