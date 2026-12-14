import VerifiedTalmud.Catalog
/-! 69b:1. Read with the mishna, the first flag marks a tree within the field’s boundary, the second one that needs its own boundary, like a grafted carob or a sycamore trunk; the latter are excluded. The first flag marks a sale of a field, the second a verse that names the field’s surroundings; from here boundaries are a Torah matter. -/
namespace Talmud.BoundariesAroundTheField
open Catalog

def words : List String := ["מנא", "הני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "(בראשית", "כג,", "יז)", "ויקם", "שדה", "עפרון", "אשר", "במכפלה", "וגו'", "מי", "שצריך", "לגבול", "סביב", "יצאו", "אלו", "שאין", "צריכין", "לגבול", "סביב", "אמר", "רב", "משרשיא", "מכאן", "למצרים", "מן", "התורה:"]

abbrev includedInSale (insideBoundary needsOwnBoundary : Bool) := insideBoundary && !needsOwnBoundary
abbrev boundariesCount (fieldSale namedInVerse : Bool) := fieldSale && namedInVerse

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "דאמר"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 30).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 19).take 10 = ["מי", "שצריך", "לגבול", "סביב", "יצאו", "אלו", "שאין", "צריכין", "לגבול", "סביב"]) ∧
    (includedInSale true false = true ∧ includedInSale t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 32).take 3 = ["מכאן", "למצרים", "מן"]) ∧
    (boundariesCount true true = true ∧ boundariesCount f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BoundariesAroundTheField
