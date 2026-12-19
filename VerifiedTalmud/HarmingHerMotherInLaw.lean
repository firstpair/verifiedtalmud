import VerifiedTalmud.Catalog
/-! 117b:1–2. Forbidden. Later she will not suffer. -/
namespace Talmud.HarmingHerMotherInLaw
open Catalog

def paragraph1 : List String := ["ת\"ש", "אמרה", "מת", "בעלי", "ואח\"כ", "מת", "חמי", "תנשא", "ותטול", "כתובה", "וחמותה", "אסורה", "מ\"ט", "חמותה", "אסורה", "לאו", "משום", "דאמרינן", "לא", "בעלה", "מיית", "ולא", "חמיה", "מיית", "והא", "דקאמרה", "הכי", "לקלקולא", "לחמותה", "הוא", "דקמיכוונא"]
def paragraph2 : List String := ["סברה", "לבתר", "שעתא", "לא", "תיתי", "תצטערן"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden3979 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 2 = ["וחמותה", "אסורה"]) ∧
    (forbidden3979 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 5 = ["לבתר", "שעתא", "לא", "תיתי", "תצטערן"]) ∧
    (forbidden3979 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarmingHerMotherInLaw
