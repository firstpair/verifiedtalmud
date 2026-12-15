import VerifiedTalmud.Catalog
/-! 84b:10. Read the conjunction on the second speaker as introducing a second plea in the narrative. The narrative uses identical anonymous address formulas and opposite predicates. -/
namespace Talmud.TwoPleasAtTheDoor
open Catalog

def words : List String := ["כי", "הוו", "אתו", "בי", "תרי", "לדינא", "הוו", "קיימי", "אבבא", "אמר", "מר", "מילתיה", "ומר", "מילתיה", "נפיק", "קלא", "מעיליתיה", "ואמר", "איש", "פלוני", "אתה", "חייב", "איש", "פלוני", "אתה", "זכאי", "יומא", "חד", "הוה", "קא", "מינציא", "דביתהו", "בהדי", "שבבתא", "אמרה", "לה", "תהא", "כבעלה", "שלא", "ניתן", "לקבורה", "אמרי", "רבנן", "כולי", "האי", "ודאי", "לאו", "אורח", "ארעא"]

abbrev pleas := (words.drop 9).take 5
abbrev findings := (words.drop 18).take 8

theorem textualCase  :
    ((words.drop 6).take 8 = ["הוו", "קיימי", "אבבא", "אמר", "מר", "מילתיה", "ומר", "מילתיה"]) ∧
    (pleas = ["אמר","מר","מילתיה","ומר","מילתיה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 8 = ["איש", "פלוני", "אתה", "חייב", "איש", "פלוני", "אתה", "זכאי"]) ∧
    (findings.take 3 = (findings.drop 4).take 3 ∧ findings[3]? = some "חייב" ∧ findings[7]? = some "זכאי") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPleasAtTheDoor
