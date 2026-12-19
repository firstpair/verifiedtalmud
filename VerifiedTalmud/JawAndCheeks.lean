import VerifiedTalmud.Catalog
/-! 61a:1. Agrees. Jaw and cheeks. -/
namespace Talmud.JawAndCheeks
open Catalog

def words : List String := ["כולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בלחי", "וקוקרי:"]

abbrev dispute4301 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["כולי", "עלמא", "לא", "פליגי"]) ∧
    (dispute4301 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["כי", "פליגי", "בלחי", "וקוקרי:"]) ∧
    (dispute4301 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JawAndCheeks
