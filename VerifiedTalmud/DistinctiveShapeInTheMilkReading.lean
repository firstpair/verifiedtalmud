import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:12. Read Rabbi Yehoshua’s instruction in 36a:11 literally in this alternative. Ravina’s recognizable shape addresses confusion with ordinary bread while the first-day restriction remains. Compare only these two restrictions. Plain dough is assumed otherwise suitable. -/
namespace Talmud.DistinctiveShapeInTheMilkReading
open Catalog

def words : List String := ["ואיבעית", "אימא", "לעולם", "בחלבא", "כדאמר", "רבינא", "כעין", "תורא", "שרי", "הכא", "נמי", "כעין", "תורא:"]

def context36ap11 : List String := ["כדאמר", "להו", "ר'", "יהושע", "לבניה", "יומא", "קמא", "לא", "תלושו", "לי", "בחלבא", "מכאן", "ואילך", "לושו", "לי", "בחלבא", "והתניא", "אין", "לשין", "את", "העיסה", "בחלב", "ואם", "לש", "כל", "הפת", "אסורה", "מפני", "הרגל", "עבירה", "אלא", "הכי", "קאמר", "יומא", "קמא", "לא", "תלושו", "לי", "בדובשא", "מכאן", "ואילך", "לושו", "לי", "בדובשא"]
def context36ap12 : List String := ["ואיבעית", "אימא", "לעולם", "בחלבא", "כדאמר", "רבינא", "כעין", "תורא", "שרי", "הכא", "נמי", "כעין", "תורא:"]
abbrev allowed2082 (first milk marked : Bool) := !milk || (!first && marked)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context36ap11.drop 2).take 2 = ["ר'", "יהושע"]) else
  if p = «ravina-unspecified» then decide ((context36ap12.drop 5).take 1 = ["רבינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «ravina-unspecified» = true ∧
     (words.drop 2).take 7 = ["לעולם", "בחלבא", "כדאמר", "רבינא", "כעין", "תורא", "שרי"]) ∧
    (allowed2082 f true true ≠ allowed2082 f true false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «ravina-unspecified» = true ∧
     (words.drop 9).take 4 = ["הכא", "נמי", "כעין", "תורא:"]) ∧
    (allowed2082 f true m ≠ allowed2082 f false m ↔ f = true ∨ m = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.DistinctiveShapeInTheMilkReading
