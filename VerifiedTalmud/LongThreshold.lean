import VerifiedTalmud.Catalog
/-! 98a:9–10. Remembers. Reads. -/
namespace Talmud.LongThreshold
open Catalog

def paragraph9 : List String := ["הכא", "במאי", "עסקינן", "באיסקופה", "ארוכה", "אדהכי", "והכי", "מידכר"]
def paragraph10 : List String := ["ואיבעית", "אימא", "לעולם", "באסקופה", "שאינה", "ארוכה", "וסתם", "כתבי", "הקדש", "עיוני", "מעיין", "בהו", "ומנח", "להו", "וליחוש", "דילמא", "מעיין", "בהו", "ברה\"ר", "ועייל", "להו", "בהדיא", "לרה\"י"]

def words : List String := paragraph9 ++ paragraph10
abbrev remembers5102 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["באיסקופה", "ארוכה", "אדהכי", "והכי", "מידכר"]) ∧
    (remembers5102 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["וסתם", "כתבי", "הקדש", "עיוני", "מעיין", "בהו"]) ∧
    (remembers5102 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LongThreshold
