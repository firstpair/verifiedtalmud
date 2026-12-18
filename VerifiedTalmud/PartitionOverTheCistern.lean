import VerifiedTalmud.Catalog
/-! 16b:1. The flag says whether one follows Beit Hillel. No more stringent than the wall between them. -/
namespace Talmud.PartitionOverTheCistern
open Catalog

def words : List String := ["בית", "שמאי", "אומרים", "מלמעלה", "ובית", "הלל", "אומרים", "מלמטה", "אמר", "ר'", "יהודה", "לא", "תהא", "מחיצה", "גדולה", "מן", "הכותל", "שביניהן"]

abbrev placement2787 (hillel : Bool) : String := if hillel then "below" else "above"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["אמר", "ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["בית", "שמאי", "אומרים", "מלמעלה", "ובית", "הלל", "אומרים", "מלמטה"]) ∧
    (placement2787 true ≠ placement2787 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 7 = ["לא", "תהא", "מחיצה", "גדולה", "מן", "הכותל", "שביניהן"]) ∧
    (placement2787 true = "below") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartitionOverTheCistern
