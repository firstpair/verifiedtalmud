import VerifiedTalmud.Catalog
/-! 85a:10. From the first husband. From the second. -/
namespace Talmud.KetubaFromTheFirstHusband
open Catalog

def words : List String := ["מכלל", "דאיכא", "דאית", "לה", "מיבם", "חסורי", "מיחסרא", "והכי", "קתני", "כתובתה", "על", "נכסי", "בעלה", "הראשון", "ואי", "לית", "לה", "מראשון", "תקינו", "לה", "משני", "ואם", "היתה", "שניה", "לבעל", "אפי'", "מיבם", "אין", "לה:"]

abbrev fromFirst3887 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 5 = ["כתובתה", "על", "נכסי", "בעלה", "הראשון"]) ∧
    (fromFirst3887 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["ואי", "לית", "לה", "מראשון", "תקינו", "לה", "משני"]) ∧
    (fromFirst3887 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KetubaFromTheFirstHusband
