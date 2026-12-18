import VerifiedTalmud.Catalog
/-! 24a:9. The flag says whether the days forewarn the ox. The question stands. -/
namespace Talmud.ThreeDaysForOxOrMan
open Catalog

def words : List String := ["אבעיא", "להו", "שלשה", "ימים", "דקתני", "לייעודי", "תורא", "או", "לייעודי", "גברא"]

abbrev asked2884 (forOx : Bool) : Bool := forOx

theorem textualCase  :
    ((words.drop 0).take 5 = ["אבעיא", "להו", "שלשה", "ימים", "דקתני"]) ∧
    (asked2884 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["לייעודי", "תורא", "או", "לייעודי", "גברא"]) ∧
    (asked2884 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeDaysForOxOrMan
