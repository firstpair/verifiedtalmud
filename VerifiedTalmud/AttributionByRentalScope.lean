import VerifiedTalmud.Catalog
/-! 21b:1. True selects Rabbi Yose and false Rabbi Meir. Test only incompatibility with permission to rent everywhere. Absence of a stated restriction leaves both candidates possible on this test alone. -/
namespace Talmud.AttributionByRentalScope
open Catalog

def words : List String := ["וסתמא", "כרבי", "מאיר", "דאי", "ר'", "יוסי", "בכל", "דוכתא", "מוגרי:"]

abbrev fitsRental (yose restricts : Bool) := !(yose && restricts)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["כרבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["וסתמא", "כרבי", "מאיר"] ∧
     (words.drop 3).take 6 = ["דאי", "ר'", "יוסי", "בכל", "דוכתא", "מוגרי:"]) ∧
    (fitsRental y true = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 6 = ["דאי", "ר'", "יוסי", "בכל", "דוכתא", "מוגרי:"]) ∧
    (fitsRental true r ≠ fitsRental false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AttributionByRentalScope
