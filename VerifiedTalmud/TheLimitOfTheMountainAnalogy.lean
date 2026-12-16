import VerifiedTalmud.Catalog
/-! 45b:4. In the preceding paragraph Rabbi Yose son of Rabbi Yehuda considers extending the mountain analogy to a tree. A specific contrary verse blocks that extension. Within this opinion the express reference to asherim overrides the analogy even for a tree worshipped after planting. -/
namespace Talmud.TheLimitOfTheMountainAnalogy
open Catalog

def words : List String := ["ת\"ל", "(דברים", "יב,", "ג)", "ואשריהם", "תשרפון", "באש"]

abbrev exempt469 (locationReading treeOverride : Bool) := locationReading && !treeOverride

theorem textualCase (o : Bool) :
    ((words.drop 0).take 4 = ["ת\"ל", "(דברים", "יב,", "ג)"]) ∧
    (exempt469 true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (l : Bool) :
    ((words.drop 4).take 3 = ["ואשריהם", "תשרפון", "באש"]) ∧
    (exempt469 l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheLimitOfTheMountainAnalogy
