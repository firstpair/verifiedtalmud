import VerifiedTalmud.Catalog
/-! 37a:6. The flag says whether a handgrip is left. No interposition. -/
namespace Talmud.LeaveAHandgrip
open Catalog

def words : List String := ["אמר", "להו", "רבה", "להנהו", "מגדלי", "הושענא", "דבי", "ריש", "גלותא", "בי", "גדליתו", "הושענא", "דבי", "ריש", "גלותא", "שיירי", "ביה", "בית", "יד", "כי", "היכי", "דלא", "תיהוי", "חציצה"]

abbrev interposition3117 (handgrip : Bool) : Bool := !handgrip

theorem textualCase  :
    ((words.drop 9).take 10 = ["בי", "גדליתו", "הושענא", "דבי", "ריש", "גלותא", "שיירי", "ביה", "בית", "יד"]) ∧
    (interposition3117 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["כי", "היכי", "דלא", "תיהוי", "חציצה"]) ∧
    (interposition3117 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeaveAHandgrip
