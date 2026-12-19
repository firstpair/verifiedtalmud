import VerifiedTalmud.Catalog
/-! 49a:1–2. Impurity outside work. Asked. -/
namespace Talmud.WetFromThemselves
open Catalog

def paragraph1 : List String := ["וגזרו", "רבנן", "על", "טומאה", "שלא", "בשעת", "מלאכה", "משום", "טומאה", "שבשעת", "מלאכה", "ועל", "הזאה", "שבשעת", "מלאכה", "משום", "הזאה", "שלא", "בשעת", "מלאכה:"]
def paragraph2 : List String := ["בזמן", "שהן", "לחין:", "איבעיא", "להו", "לחין", "מחמת", "עצמן", "או", "דילמא", "לחין", "מחמת", "דבר", "אחר"]

def words : List String := paragraph1 ++ paragraph2
abbrev asked3855 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["וגזרו", "רבנן", "על", "טומאה", "שלא", "בשעת", "מלאכה"]) ∧
    (asked3855 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 9 = ["לחין", "מחמת", "עצמן", "או", "דילמא", "לחין", "מחמת", "דבר", "אחר"]) ∧
    (asked3855 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WetFromThemselves
