import VerifiedTalmud.Catalog
/-! 35b:1. The flag says whether he is lashed. He tore silk while striking. -/
namespace Talmud.TornSilkDuringFlogging
open Catalog

def words : List String := ["סוף", "סוף", "לאו", "בר", "תשלומין", "הוא", "לא", "צריכא", "דבהדי", "דמחייה", "קרע", "שיראין", "דיליה"]

abbrev pays2956 (lashed : Bool) : Bool := !lashed

theorem textualCase  :
    ((words.drop 0).take 6 = ["סוף", "סוף", "לאו", "בר", "תשלומין", "הוא"]) ∧
    (pays2956 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["לא", "צריכא", "דבהדי", "דמחייה", "קרע", "שיראין", "דיליה"]) ∧
    (pays2956 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TornSilkDuringFlogging
