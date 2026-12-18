import VerifiedTalmud.Catalog
/-! 53a:4–5. On the edge. Count cubits from the edge. It is valid; beyond that it is not. -/
namespace Talmud.EdgeOfTheCorner
open Catalog

def paragraph4 : List String := ["מיתיבי", "חטאת", "הציבור", "והיחיד", "כיצד", "מתן", "דמן", "היה", "עולה", "לכבש", "ופנה", "לסובב", "ובא", "לו", "לקרן", "דרומית", "מזרחית", "וטובל", "באצבעו", "הימנית", "המיומנת", "שבימין", "מן", "הדם", "שבמזרק", "וחומר", "בגודלו", "מלמעלה", "ובאצבעו", "קטנה", "מלמטה", "ומחטא", "ויורד", "כנגד", "חודה", "של", "קרן", "עד", "שמכלה", "כל", "הדם", "שבאצבע", "וכן", "כל", "קרן", "וקרן"]
def paragraph5 : List String := ["הכי", "קאמר", "מצוה", "בחודה", "אי", "עבד", "אמה", "אילך", "ואמה", "אילך", "לית", "לן", "בה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev valid2339 (cubitsFromEdge : Nat) := cubitsFromEdge ≤ 1

theorem textualCase  :
    ((words.drop 46).take 4 = ["הכי", "קאמר", "מצוה", "בחודה"]) ∧
    (valid2339 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 50).take 9 = ["אי", "עבד", "אמה", "אילך", "ואמה", "אילך", "לית", "לן", "בה:"]) ∧
    (valid2339 1 = true ∧ valid2339 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EdgeOfTheCorner
