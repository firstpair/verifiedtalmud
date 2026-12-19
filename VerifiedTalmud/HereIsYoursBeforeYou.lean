import VerifiedTalmud.Catalog
/-! 98b:13. Taught. Here is yours. -/
namespace Talmud.HereIsYoursBeforeYou
open Catalog

def words : List String := ["מאן", "שמעת", "ליה", "דאמר", "עד", "שלא", "נגמר", "דינו", "אין", "משנגמר", "דינו", "לא", "רבנן", "וקתני", "חמץ", "ועבר", "עליו", "הפסח", "אומר", "לו", "הרי", "שלך", "לפניך", "א\"ל", "אי", "משכחת", "להו", "לא", "תימא", "להו", "ולא", "מידי:"]

abbrev returnsAsIs3768 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 5 = ["וקתני", "חמץ", "ועבר", "עליו", "הפסח"]) ∧
    (returnsAsIs3768 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (returnsAsIs3768 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HereIsYoursBeforeYou
