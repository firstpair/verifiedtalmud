import VerifiedTalmud.Catalog
/-! 92b:1–2. Horn, finger, edge, fire. More. -/
namespace Talmud.HornFingerEdgeFire
open Catalog

def paragraph1 : List String := ["וקרן", "ואצבע", "וחודה", "ואישים"]
def paragraph2 : List String := ["אדרבה", "חטאת", "העוף", "הוה", "ליה", "לרבויי", "שכן", "חוץ", "כמותה", "ואכילה", "כמותה", "הנך", "נפישין"]

def words : List String := paragraph1 ++ paragraph2
abbrev many5199 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וקרן", "ואצבע", "וחודה", "ואישים"]) ∧
    (many5199 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 2 = ["הנך", "נפישין"]) ∧
    (many5199 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HornFingerEdgeFire
