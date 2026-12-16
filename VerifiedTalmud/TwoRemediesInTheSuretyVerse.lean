import VerifiedTalmud.Catalog
/-! 173b:12. In the two alternatives of the gloss the first coordinate represents opening the hand in repayment and the second enlisting friends to seek forgiveness. The gloss contrasts a monetary claim with the alternative of a verbal wrong. Exactly one response is selected in these two cases. -/
namespace Talmud.TwoRemediesInTheSuretyVerse
open Catalog

def words : List String := ["ואומר", "(משלי", "ו,", "א)", "בני", "אם", "ערבת", "לרעך", "תקעת", "לזר", "כפיך", "נוקשת", "באמרי", "פיך", "נלכדת", "באמרי", "פיך", "עשה", "זאת", "אפוא", "בני", "והנצל", "כי", "באת", "בכף", "רעך", "לך", "התרפס", "ורהב", "רעיך", "אם", "ממון", "יש", "לו", "בידך", "התר", "לו", "פיסת", "יד", "ואם", "לאו", "הרבה", "עליו", "ריעים"]

abbrev response493 (money : Bool) := (money,!money)

theorem textualCase  :
    ((words.drop 30).take 9 = ["אם", "ממון", "יש", "לו", "בידך", "התר", "לו", "פיסת", "יד"]) ∧
    (response493 true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 39).take 5 = ["ואם", "לאו", "הרבה", "עליו", "ריעים"]) ∧
    ((response493 m).2 = true ↔ (response493 m).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoRemediesInTheSuretyVerse
