import VerifiedTalmud.Catalog
/-! 119b:7–8. The flag says whether son died first. Not trusted. -/
namespace Talmud.SonThenHusbandTrusted
open Catalog

def paragraph7 : List String := ["וליצרכה", "דלמא", "איכא", "דהוי", "בחליצה", "ולא", "הוי", "בהכרזה", "ואמרי", "קשרו", "חלוצה", "לכהן"]
def paragraph8 : List String := ["תנן", "ניתן", "לי", "בן", "במדינת", "הים", "ואמרה", "מת", "בני", "ואחר", "כך", "בעלי", "נאמנת", "מת", "בעלי", "ואחר", "כך", "בני", "אינה", "נאמנת", "וחוששין", "לדבריה", "וחולצת", "ולא", "מתייבמת"]

def words : List String := paragraph7 ++ paragraph8
abbrev trusted4872 (sonFirst : Bool) : Bool := sonFirst

theorem textualCase  :
    ((words.drop 19).take 6 = ["מת", "בני", "ואחר", "כך", "בעלי", "נאמנת"]) ∧
    (trusted4872 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 7 = ["מת", "בעלי", "ואחר", "כך", "בני", "אינה", "נאמנת"]) ∧
    (trusted4872 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonThenHusbandTrusted
