import VerifiedTalmud.Catalog
/-! 37a:1–2. Combining permitted with forbidden when non-sacred is majority. Present-day teruma is rabbinic. -/
namespace Talmud.TerumaPresentDayRabbinic
open Catalog

def paragraph1 : List String := ["בשלמא", "לדידי", "דאמינא", "משום", "דהיתר", "מצטרף", "לאיסור", "כגון", "דנפישי", "חולין", "אלא", "לדידך", "דאמרת", "משום", "דאיכא", "כזית", "בכדי", "אכילת", "פרס", "כי", "נפישי", "חולין", "מאי", "הוי"]
def paragraph2 : List String := ["אמר", "ליה", "הנח", "לתרומה", "בזמן", "הזה", "דרבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev biblicalTeruma4456 (presentDay : Bool) : Bool := !presentDay

theorem textualCase  :
    ((words.drop 7).take 3 = ["כגון", "דנפישי", "חולין"]) ∧
    (biblicalTeruma4456 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 5 = ["הנח", "לתרומה", "בזמן", "הזה", "דרבנן"]) ∧
    (biblicalTeruma4456 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerumaPresentDayRabbinic
