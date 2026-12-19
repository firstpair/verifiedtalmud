import VerifiedTalmud.Catalog
/-! 30b:1–2. No concern. No concern. -/
namespace Talmud.UncoveredWineAfterThreeDays
open Catalog

def paragraph1 : List String := ["מכאן", "ואילך", "אין", "בו", "משום", "גילוי", "ואין", "בו", "משום", "יין", "נסך", "ונהרדעי", "אמרי", "אפי'", "לבתר", "תלתא", "יומי", "חיישינן", "משום", "גילוי", "מ\"ט", "זימנין", "מיקרי", "שתי"]
def paragraph2 : List String := ["ת\"ר", "יין", "תוסס", "אין", "בו", "משום", "גילוי", "וכמה", "תסיסתו", "ג'", "ימים", "השחלים", "אין", "בהם", "משום", "גילוי", "ובני", "גולה", "נהגו", "בהן", "איסור", "ולא", "אמרן", "אלא", "דלית", "בהו", "חלא", "אבל", "אית", "בהו", "חלא", "מיגרי", "בהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev concern4879 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["מכאן", "ואילך", "אין", "בו", "משום", "גילוי"]) ∧
    (concern4879 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["יין", "תוסס", "אין", "בו", "משום", "גילוי"]) ∧
    (concern4879 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncoveredWineAfterThreeDays
