import VerifiedTalmud.Catalog
/-! 149a:7. The flag says whether the writing is engraved. Engraved. -/
namespace Talmud.WritingOnAWall
open Catalog

def words : List String := ["היכי", "דמי", "אילימא", "דכתיב", "מיכתב", "מ\"ש", "הכא", "ומ\"ש", "הכא", "אלא", "לאו", "דחייק", "וקתני", "מכתב", "שעל", "גבי", "הכותל", "אבל", "לא", "מכתב", "שע\"ג", "טבלא", "ופינקס"]

abbrev forbidden2692 (engraved : Bool) : Bool := engraved

theorem textualCase  :
    ((words.drop 0).take 4 = ["היכי", "דמי", "אילימא", "דכתיב"]) ∧
    (forbidden2692 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["אלא", "לאו", "דחייק"]) ∧
    (forbidden2692 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WritingOnAWall
