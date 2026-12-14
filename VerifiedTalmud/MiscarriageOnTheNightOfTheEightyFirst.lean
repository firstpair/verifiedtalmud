import VerifiedTalmud.Catalog
/-! 3a:1–2. The flag marks Beit Hillel, who obligate her; Beit Shammai exempt her. The schools have no catalog entry. The night equals the day for impurity, so it should equal it for the offering too. -/
namespace Talmud.MiscarriageOnTheNightOfTheEightyFirst
open Catalog

def paragraph1 : List String := ["המפלת", "אור", "לשמונים", "ואחד", "בית", "שמאי", "פוטרין", "מקרבן", "ובית", "הלל", "מחייבים"]
def paragraph2 : List String := ["אמרו", "(להן)", "בית", "הלל", "לבית", "שמאי", "מאי", "שנא", "אור", "שמנים", "ואחד", "מיום", "שמנים", "ואחד", "אם", "שיוה", "לו", "לטומאה", "לא", "ישוה", "לו", "לקרבן", "מדקאמר", "ב\"ה", "לב\"ש", "מאי", "שנא", "אור", "שמונים", "ואחד", "מיום", "שמונים", "ואחד", "שמע", "מינה", "אור", "אורתא", "הוא", "שמע", "מינה"]

def words : List String := paragraph1 ++ paragraph2
abbrev offeringDue (hillel : Bool) : Bool := hillel
abbrev sameStatus (impurity : Bool) : Bool := impurity

theorem textualCase  :
    ((words.drop 4).take 7 = ["בית", "שמאי", "פוטרין", "מקרבן", "ובית", "הלל", "מחייבים"]) ∧
    (offeringDue true = true ∧ offeringDue false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 8 = ["אם", "שיוה", "לו", "לטומאה", "לא", "ישוה", "לו", "לקרבן"]) ∧
    (sameStatus true = offeringDue true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiscarriageOnTheNightOfTheEightyFirst
