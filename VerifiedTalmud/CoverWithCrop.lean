import VerifiedTalmud.Catalog
/-! 27b:1. Covers. Honor above. -/
namespace Talmud.CoverWithCrop
open Catalog

def words : List String := ["ופדר", "קמא", "דכתב", "רחמנא", "למה", "לי", "מיבעי", "ליה", "לכדתניא", "כיצד", "הוא", "עושה", "חופה", "את", "הפדר", "על", "בית", "השחיטה", "ומעלהו", "וזהו", "דרך", "כבוד", "של", "מעלה"]

abbrev honor5483 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 7 = ["חופה", "את", "הפדר", "על", "בית", "השחיטה", "ומעלהו"]) ∧
    (honor5483 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["וזהו", "דרך", "כבוד", "של", "מעלה"]) ∧
    (honor5483 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoverWithCrop
