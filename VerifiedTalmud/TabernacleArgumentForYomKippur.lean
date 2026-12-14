import VerifiedTalmud.Catalog
/-! 9a:9–10. They argued a fortiori from the Tabernacle, whose individual offerings overrode Shabbat; while the argument stands it permits the feast. The first flag is a need of the Most High; the second that the argument is refuted. The argument can be refuted: there Shabbat yielded to a need of the Most High, here the feasting is an ordinary need, and without eating and drinking there is no rejoicing. Once refuted, only a need of the Most High is permitted. -/
namespace Talmud.TabernacleArgumentForYomKippur
open Catalog

def paragraph9 : List String := ["מאי", "דרוש", "אמרו", "קל", "וחומר", "ומה", "משכן", "שאין", "קדושתו", "קדושת", "עולם", "וקרבן", "יחיד", "דוחה", "שבת", "דאיסור", "סקילה", "מקדש", "דקדושתו", "קדושת", "עולם", "וקרבן", "צבור", "ויום", "הכפורים", "דענוש", "כרת", "לא", "כ\"ש"]
def paragraph10 : List String := ["אלא", "אמאי", "היו", "דואגים", "התם", "צורך", "גבוה", "הכא", "צורך", "הדיוט", "הכא", "נמי", "מיעבד", "ליעבדו", "מיכל", "לא", "ניכלו", "ולא", "לישתו", "אין", "שמחה", "בלא", "אכילה", "ושתיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayFeast (forOnHigh refuted : Bool) := !refuted || forOnHigh

theorem textualCase (f : Bool) :
    ((words.drop 0).take 11 = ["מאי", "דרוש", "אמרו", "קל", "וחומר", "ומה", "משכן", "שאין", "קדושתו", "קדושת", "עולם"]) ∧
    (mayFeast f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    ((words.drop 33).take 6 = ["התם", "צורך", "גבוה", "הכא", "צורך", "הדיוט"]) ∧
    (mayFeast false true = false ∧ mayFeast true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TabernacleArgumentForYomKippur
