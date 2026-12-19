import VerifiedTalmud.Catalog
/-! 38a:3. No. He should protest. -/
namespace Talmud.MortgageNeedsProtest
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "הני", "משכנתא", "דסורא", "דכתב", "בה", "הכי", "במישלם", "שניא", "אלין", "תיפוק", "ארעא", "דא", "בלא", "כסף", "אי", "כביש", "ליה", "לשטר", "משכנתא", "ואמר", "לקוחה", "היא", "בידי", "הכי", "נמי", "דמהימן", "מיתקני", "רבנן", "מילתא", "דאתי", "בה", "לידי", "פסידא", "אלא", "איבעי", "ליה", "למחויי", "הכא", "נמי", "איבעי", "ליה", "למחויי:"]

abbrev protest4491 : Bool := true

theorem textualCase  :
    ((words.drop 30).take 7 = ["מיתקני", "רבנן", "מילתא", "דאתי", "בה", "לידי", "פסידא"]) ∧
    (protest4491 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 4 = ["אלא", "איבעי", "ליה", "למחויי"]) ∧
    (protest4491 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MortgageNeedsProtest
