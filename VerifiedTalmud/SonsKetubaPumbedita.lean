import VerifiedTalmud.Catalog
/-! 55a:3–8. Not from liens. Needed. -/
namespace Talmud.SonsKetubaPumbedita
open Catalog

def paragraph3 : List String := ["איתמר", "כתובת", "בנין", "דכרין", "פומבדיתא", "אמרי", "לא", "טרפא", "ממשעבדי", "ירתון", "תנן"]
def paragraph4 : List String := ["בני", "מתא", "מחסיא", "אמרי", "טרפא", "ממשעבדי", "יסבון", "תנן", "והלכתא", "לא", "טרפא", "ממשעבדי", "ירתון", "תנן"]
def paragraph5 : List String := ["מטלטלי", "ואיתנהו", "בעינייהו", "בלא", "שבועה"]
def paragraph6 : List String := ["ליתנהו", "בעינייהו", "פומבדיתא", "אמרי", "בלא", "שבועה", "בני", "מתא", "מחסיא", "אמרי", "בשבועה", "והלכתא", "בלא", "שבועה"]
def paragraph7 : List String := ["ייחד", "לה", "ארעא", "בארבעה", "מצרנהא", "בלא", "שבועה", "בחד", "מצרא", "פומבדיתא", "אמרי", "בלא", "שבועה", "בני", "מתא", "מחסיא", "אמרי", "בשבועה", "והלכתא", "בלא", "שבועה"]
def paragraph8 : List String := ["אמר", "לעדים", "כתבו", "וחתמו", "והבו", "ליה", "קנו", "מיניה", "לא", "צריך", "אימלוכי", "ביה", "לא", "קנו", "מיניה", "פומבדיתא", "אמרי", "לא", "צריך", "אימלוכי", "ביה", "בני", "מתא", "מחסיא", "אמרי", "צריך", "אימלוכי", "ביה", "והלכתא", "צריך", "אימלוכי", "ביה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev collects5014 : Bool := false

theorem textualCase  :
    ((words.drop 19).take 4 = ["והלכתא", "לא", "טרפא", "ממשעבדי"]) ∧
    (collects5014 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 93).take 4 = ["והלכתא", "צריך", "אימלוכי", "ביה:"]) ∧
    (collects5014 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonsKetubaPumbedita
