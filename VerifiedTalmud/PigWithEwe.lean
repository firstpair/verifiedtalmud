import VerifiedTalmud.Catalog
/-! 24b:1–4. Asked. Unresolved. -/
namespace Talmud.PigWithEwe
open Catalog

def paragraph1 : List String := ["אחאי", "בריבי", "ראה", "חזיר", "שכרוך", "אחר", "רחל", "מהו", "מאי", "קמיבעיא", "ליה", "אילימא", "לבכורה", "וקמיבעיא", "ליה", "אי", "הלכתא", "כרשב\"ג", "אי", "הלכתא", "כרבנן", "תיבעי", "ליה", "טלה"]
def paragraph2 : List String := ["כי", "קמיבעיא", "ליה", "לבכורה", "ואליבא", "דרבנן", "לאכילה", "ואליבא", "דרשב\"ג"]
def paragraph3 : List String := ["לבכורה", "ואפי'", "לרבנן", "דאמרי", "מרחמא", "כי", "מרחמא", "דמינה", "דלא", "מינה", "לא", "או", "דלמא", "דלא", "מינה", "נמי", "מרחמא"]
def paragraph4 : List String := ["לאכילה", "ואפי'", "לרשב\"ג", "אם", "תמצא", "לומר", "סבר", "יולדת", "מרחמא", "דמינה", "דלאו", "מינה", "לא", "או", "דלמא", "דלאו", "מינה", "נמי", "מרחמא", "תיקו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev resolved5273 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 6 = ["ראה", "חזיר", "שכרוך", "אחר", "רחל", "מהו"]) ∧
    (resolved5273 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 63).take 7 = ["או", "דלמא", "דלאו", "מינה", "נמי", "מרחמא", "תיקו:"]) ∧
    (resolved5273 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PigWithEwe
