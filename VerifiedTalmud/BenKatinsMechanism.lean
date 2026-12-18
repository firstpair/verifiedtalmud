import VerifiedTalmud.Catalog
/-! 28b:1–2. Ben Katin’s mechanism. Cleared the coals. -/
namespace Talmud.BenKatinsMechanism
open Catalog

def paragraph1 : List String := ["ולא", "היו", "שומעין", "את", "קולו", "עד", "שהיו", "שומעין", "קול", "העץ", "שעשה", "בן", "קטין", "מוכני", "לכיור", "והן", "אומרים", "הגיע", "עת", "קידש", "ידיו", "ורגליו", "מן", "הכיור", "נטל", "מחתת", "הכסף", "ועלה", "לראש", "המזבח"]
def paragraph2 : List String := ["פינה", "את", "הגחלים", "הילך", "חותה", "את", "המאוכלות", "הפנימיות", "ירד", "הגיע", "לרצפה", "הפך", "פניו", "לצפון", "הולך", "במזרחו", "של", "כבש", "כעשר", "אמות", "צבר", "את", "הגחלים", "על", "גבי", "הרצפה", "רחוק", "מן", "הכבש", "שלשה", "טפחים", "מקום", "שנותנים", "מוראת", "העוף", "ודישון", "מזבח", "הפנימי", "ודישון", "המנורה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev steps3261 : List String := ["sanctify hands","silver pan","clear coals","heap coals"]

theorem textualCase  :
    ((words.drop 10).take 5 = ["שעשה", "בן", "קטין", "מוכני", "לכיור"]) ∧
    (steps3261.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 4 = ["פינה", "את", "הגחלים", "הילך"]) ∧
    (steps3261.head? = some "sanctify hands") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenKatinsMechanism
