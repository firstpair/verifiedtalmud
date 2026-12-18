import VerifiedTalmud.Catalog
/-! 100b:1–2. By kind. No limit. -/
namespace Talmud.RoadToCitiesOfRefuge
open Catalog

def paragraph1 : List String := ["דרך", "הרבים", "שש", "עשרה", "אמות", "דרך", "ערי", "מקלט", "שלשים", "ושתים", "אמות", "א\"ר", "הונא", "מאי", "קראה", "דכתיב", "(דברים", "יט,", "ג)", "תכין", "לך", "הדרך", "דרך", "הדרך:"]
def paragraph2 : List String := ["דרך", "המלך", "אין", "לה", "שיעור:", "שהמלך", "פורץ", "גדר", "לעשות", "לו", "דרך", "ואין", "ממחין", "בידו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev width3183 (refuge : Bool) : Nat := if refuge then 32 else 16

theorem textualCase  :
    ((words.drop 0).take 11 = ["דרך", "הרבים", "שש", "עשרה", "אמות", "דרך", "ערי", "מקלט", "שלשים", "ושתים", "אמות"]) ∧
    (width3183 false = 16) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["דרך", "המלך", "אין", "לה", "שיעור:"]) ∧
    (width3183 true = 2 * width3183 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoadToCitiesOfRefuge
