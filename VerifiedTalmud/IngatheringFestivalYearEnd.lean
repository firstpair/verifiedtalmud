import VerifiedTalmud.Catalog
/-! 13a:1–2. Until Sukkot. Year end. -/
namespace Talmud.IngatheringFestivalYearEnd
open Catalog

def paragraph1 : List String := ["ודלמא", "לא", "עייל", "כלל", "וקאמר", "רחמנא", "תשמט", "ותיזיל", "עד", "חג", "הסוכות"]
def paragraph2 : List String := ["לא", "סלקא", "דעתך", "דכתיב", "(שמות", "כג,", "טז)", "וחג", "האסיף", "בצאת", "השנה", "מאי", "אסיף", "אילימא", "חג", "הבא", "בזמן", "אסיפה", "הכתיב", "באספך"]

def words : List String := paragraph1 ++ paragraph2
abbrev yearEnd5630 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 5 = ["תשמט", "ותיזיל", "עד", "חג", "הסוכות"]) ∧
    (yearEnd5630 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["וחג", "האסיף", "בצאת", "השנה"]) ∧
    (yearEnd5630 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IngatheringFestivalYearEnd
