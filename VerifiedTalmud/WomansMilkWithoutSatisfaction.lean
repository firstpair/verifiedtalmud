import VerifiedTalmud.Catalog
/-! 13a:17–18. The flags say whether it is a woman’s and whether wanted. Still renders susceptible. -/
namespace Talmud.WomansMilkWithoutSatisfaction
open Catalog

def paragraph17 : List String := ["דקתני", "חלב", "אשה", "מטמא", "בין", "לרצון", "ובין", "שלא", "לרצון", "בהמה", "אינה", "מטמא", "אלא", "לרצון"]
def paragraph18 : List String := ["מאי", "לאו", "שלא", "לרצון", "דלא", "ניחא", "ליה", "וקתני", "מטמא"]

def words : List String := paragraph17 ++ paragraph18
abbrev susceptible3344 (woman wanted : Bool) : Bool := woman || wanted

theorem textualCase  :
    ((words.drop 1).take 8 = ["חלב", "אשה", "מטמא", "בין", "לרצון", "ובין", "שלא", "לרצון"]) ∧
    (susceptible3344 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 9 = ["מאי", "לאו", "שלא", "לרצון", "דלא", "ניחא", "ליה", "וקתני", "מטמא"]) ∧
    (susceptible3344 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomansMilkWithoutSatisfaction
