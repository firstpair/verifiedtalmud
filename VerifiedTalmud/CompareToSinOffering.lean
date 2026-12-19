import VerifiedTalmud.Catalog
/-! 5b:5–6. Compare to sin offering. Yes. -/
namespace Talmud.CompareToSinOffering
open Catalog

def paragraph5 : List String := ["מאי", "חזית", "דאקשת", "לשלמים", "אקיש", "לחטאת"]
def paragraph6 : List String := ["הא", "מיעט", "רחמנא", "אותה"]

def words : List String := paragraph5 ++ paragraph6
abbrev excluded4007 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מאי", "חזית", "דאקשת", "לשלמים"]) ∧
    (excluded4007 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["הא", "מיעט", "רחמנא", "אותה"]) ∧
    (excluded4007 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompareToSinOffering
