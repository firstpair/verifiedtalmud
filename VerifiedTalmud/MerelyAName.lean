import VerifiedTalmud.Catalog
/-! 104a:3. Say. Only the name. -/
namespace Talmud.MerelyAName
open Catalog

def words : List String := ["אם", "אמר", "לו", "חכור", "לי", "שדה", "בית", "השלחין", "זה", "[וכו']:", "ואמאי", "לימא", "ליה", "שמא", "בעלמא", "אמרי", "לך", "מי", "לא", "תניא", "האומר", "לחבירו", "בית", "כור", "עפר", "אני", "מוכר", "לך", "אע\"פ", "שאין", "בו", "אלא", "לתך", "הגיעו", "שלא", "מכר", "לו", "אלא", "שמא", "והוא", "דמתקרי", "בית", "כור"]

abbrev nameOnly4885 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 6 = ["לימא", "ליה", "שמא", "בעלמא", "אמרי", "לך"]) ∧
    (nameOnly4885 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 5 = ["שלא", "מכר", "לו", "אלא", "שמא"]) ∧
    (nameOnly4885 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MerelyAName
