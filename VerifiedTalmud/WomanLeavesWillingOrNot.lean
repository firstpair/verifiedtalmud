import VerifiedTalmud.Catalog
/-! 49b:8. The flag says whether it is the husband’s consent. Only willingly. -/
namespace Talmud.WomanLeavesWillingOrNot
open Catalog

def words : List String := ["מאי", "דבר", "אחר", "וכ\"ת", "כי", "היכי", "דכי", "מפיק", "לה", "איהו", "תקינו", "לה", "רבנן", "כתובה", "מיניה", "כי", "נפקא", "איהי", "נמי", "ליתקני", "ליה", "רבנן", "כתובה", "מינה", "ת\"ש", "אשה", "יוצאה", "לרצונה", "ושלא", "לרצונה", "והאיש", "אינו", "מוציא", "אלא", "לרצונו", "אפשר", "דמשהי", "לה", "בגיטא:"]

abbrev consentNeeded3495 (ofHusband : Bool) : Bool := ofHusband

theorem textualCase  :
    ((words.drop 25).take 5 = ["אשה", "יוצאה", "לרצונה", "ושלא", "לרצונה"]) ∧
    (consentNeeded3495 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 5 = ["והאיש", "אינו", "מוציא", "אלא", "לרצונו"]) ∧
    (consentNeeded3495 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomanLeavesWillingOrNot
