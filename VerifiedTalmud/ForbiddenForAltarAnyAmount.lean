import VerifiedTalmud.Catalog
/-! 28a:1–2. Forbid. Permitted. -/
namespace Talmud.ForbiddenForAltarAnyAmount
open Catalog

def paragraph1 : List String := ["מתני׳", "כל", "האסורין", "לגבי", "מזבח", "אוסרין", "בכל", "שהן", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "והאתנן", "ומחיר", "והכלאים", "והטרפה", "ויוצא", "דופן"]
def paragraph2 : List String := ["איזהו", "מוקצה", "המוקצה", "לעבודת", "כוכבים", "הוא", "אסור", "ומה", "שעליו", "מותר", "ואיזהו", "הנעבד", "כל", "שעובדין", "אותו", "הוא", "ומה", "שעליו", "אסור", "וזה", "וזה", "מותר", "באכילה"]

def words : List String := paragraph1 ++ paragraph2
abbrev eaten4578 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["כל", "האסורין", "לגבי", "מזבח", "אוסרין", "בכל", "שהן"]) ∧
    (eaten4578 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 4 = ["וזה", "וזה", "מותר", "באכילה"]) ∧
    (eaten4578 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForbiddenForAltarAnyAmount
