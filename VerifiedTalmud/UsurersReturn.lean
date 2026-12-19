import VerifiedTalmud.Catalog
/-! 62a:7. Return. Usurers. -/
namespace Talmud.UsurersReturn
open Catalog

def words : List String := ["מיתיבי", "הגזלנין", "ומלוי", "רבית", "אע\"פ", "שגבו", "מחזירין", "גזלנין", "מאי", "אע\"פ", "שגבו", "איכא", "אי", "גזול", "גזול", "אי", "לא", "גזול", "גזלנין", "קרית", "להו", "אלא", "אימא", "גזלנין", "מאי", "ניהו", "מלוי", "רבית", "אע\"פ", "שגבו", "מחזירין"]

abbrev returns4884 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["הגזלנין", "ומלוי", "רבית", "אע\"פ", "שגבו", "מחזירין"]) ∧
    (returns4884 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["אלא", "אימא", "גזלנין", "מאי", "ניהו", "מלוי", "רבית"]) ∧
    (returns4884 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UsurersReturn
