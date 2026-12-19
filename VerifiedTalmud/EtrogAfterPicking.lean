import VerifiedTalmud.Catalog
/-! 15b:1. Picking for tithe. Picking for both. -/
namespace Talmud.EtrogAfterPicking
open Catalog

def words : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "אתרוג", "אחר", "לקטתו", "למעשר", "ואחר", "חנטה", "לשביעית", "ורבותינו", "נמנו", "באושא", "אחר", "לקיטתו", "בין", "למעשר", "בין", "לשביעית"]

abbrev picking4224 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 7 = ["אתרוג", "אחר", "לקטתו", "למעשר", "ואחר", "חנטה", "לשביעית"]) ∧
    (picking4224 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 9 = ["ורבותינו", "נמנו", "באושא", "אחר", "לקיטתו", "בין", "למעשר", "בין", "לשביעית"]) ∧
    (picking4224 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EtrogAfterPicking
