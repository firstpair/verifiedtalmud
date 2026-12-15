import VerifiedTalmud.Catalog
/-! 23b:4. On the road he can see where he steps; flags: he is in water, he can see the ground. He is named only as “the Master” here, so the module names no one. In water he cannot see where he steps. -/
namespace Talmud.ShoesInWaterNotOnTheRoad
open Catalog

def words : List String := ["מאי", "טעמא", "כולה", "אורחא", "לא", "סיים", "מר", "מסאניה", "וכי", "מטי", "למיא", "סיים", "מסאניה", "אמר", "להו", "כולה", "אורחא", "חזינא", "במיא", "לא", "קא", "חזינא", "מ\"ט", "כי", "מטא", "מר", "להיזמי", "והיגי", "דלינהו", "למניה", "אמר", "להו", "זה", "מעלה", "ארוכה", "וזה", "אינה", "מעלה", "ארוכה"]

abbrev wearsShoes (inWater canSee : Bool) : Bool := inWater || !canSee

theorem textualCase  :
    ((words.drop 15).take 3 = ["כולה", "אורחא", "חזינא"]) ∧
    (wearsShoes false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["במיא", "לא", "קא", "חזינא"]) ∧
    (wearsShoes true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShoesInWaterNotOnTheRoad
