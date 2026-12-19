import VerifiedTalmud.Catalog
/-! 18a:5–6. Say. Replies to first tanna. -/
namespace Talmud.ChananyaReplyingToFirstTanna
open Catalog

def paragraph5 : List String := ["איכא", "דאמרי", "מדלא", "קתני", "חנניא", "אומר", "עושין", "חבלין", "לבור", "ופסין", "לבאר", "מכלל", "דלחנניא", "לא", "שנא", "בור", "ולא", "שנא", "באר", "חבלין", "אין", "פסין", "לא", "לימא", "מתני'", "דלא", "כחנניא"]
def paragraph6 : List String := ["אפילו", "תימא", "חנניא", "למאי", "דקאמר", "ת\"ק", "קא", "מהדר", "ליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev differs4650 : Bool := false

theorem textualCase  :
    ((words.drop 22).take 5 = ["לא", "לימא", "מתני'", "דלא", "כחנניא"]) ∧
    (differs4650 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 9 = ["אפילו", "תימא", "חנניא", "למאי", "דקאמר", "ת\"ק", "קא", "מהדר", "ליה"]) ∧
    (differs4650 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChananyaReplyingToFirstTanna
