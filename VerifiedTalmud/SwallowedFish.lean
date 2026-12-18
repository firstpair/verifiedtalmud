import VerifiedTalmud.Catalog
/-! 7b:15–17. The flags say whether the inner fish is kosher and whether it was seen being swallowed. Otherwise the non-kosher fish may have spawned it. -/
namespace Talmud.SwallowedFish
open Catalog

def paragraph15 : List String := ["מתני׳", "דג", "טמא", "שבלע", "דג", "טהור", "מותר", "באכילה", "וטהור", "שבלע", "דג", "טמא", "אסור", "באכילה", "לפי", "שאינו", "גידולו:"]
def paragraph16 : List String := ["גמ׳", "טעמא", "דחזיניה", "דבלע", "הא", "לא", "חזיניה", "דבלע", "אמרי", "אשרוצי", "אשריץ"]
def paragraph17 : List String := ["מנלן", "דתניא", "דג", "טמא", "משריץ", "דג", "טהור", "מטיל", "ביצים", "אי", "הכי", "כי", "חזינא", "דבלע", "אמרי'", "האי", "איעכלא", "והאי", "אשרוצי", "אשריץ"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev permitted2237 (innerKosher seenSwallowed : Bool) := innerKosher && seenSwallowed

theorem textualCase  :
    ((words.drop 1).take 7 = ["דג", "טמא", "שבלע", "דג", "טהור", "מותר", "באכילה"]) ∧
    (permitted2237 true true = true ∧ permitted2237 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 10 = ["טעמא", "דחזיניה", "דבלע", "הא", "לא", "חזיניה", "דבלע", "אמרי", "אשרוצי", "אשריץ"]) ∧
    (permitted2237 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwallowedFish
