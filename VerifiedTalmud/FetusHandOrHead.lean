import VerifiedTalmud.Catalog
/-! 68a:1–2. The flag says whether head. Born. -/
namespace Talmud.FetusHandOrHead
open Catalog

def paragraph1 : List String := ["מתני׳", "בהמה", "המקשה", "לילד", "והוציא", "העובר", "את", "ידו", "והחזירו", "מותר", "באכילה", "הוציא", "את", "ראשו", "אע\"פ", "שהחזירו", "הרי", "זה", "כילוד"]
def paragraph2 : List String := ["חותך", "מעובר", "שבמעיה", "מותר", "באכילה", "מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה", "זה", "הכלל", "דבר", "שגופה", "אסור", "ושאינה", "גופה", "מותר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev born5472 (head : Bool) : Bool := head

theorem textualCase  :
    ((words.drop 4).take 7 = ["והוציא", "העובר", "את", "ידו", "והחזירו", "מותר", "באכילה"]) ∧
    (born5472 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["הוציא", "את", "ראשו", "אע\"פ", "שהחזירו", "הרי", "זה", "כילוד"]) ∧
    (born5472 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FetusHandOrHead
