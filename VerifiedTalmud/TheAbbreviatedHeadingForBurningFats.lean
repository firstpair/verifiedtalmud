import VerifiedTalmud.Catalog
/-! 9a:11. The heading pairs the burning action with the fats. The continuation is abbreviated in this paragraph. After the action and its object only the abbreviation remains. A deadline requires evidence from the surrounding discussion. -/
namespace Talmud.TheAbbreviatedHeadingForBurningFats
open Catalog

def words : List String := ["הקטר", "חלבים", "וכו':"]

abbrev heading77 := words.take 2

theorem textualCase  :
    ((words.drop 0).take 3 = ["הקטר", "חלבים", "וכו':"]) ∧
    (heading77 = ["הקטר","חלבים"] ∧ words.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 3 = ["הקטר", "חלבים", "וכו':"]) ∧
    (words.drop heading77.length = ["וכו':"] ∧ words.count "השחר" = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAbbreviatedHeadingForBurningFats
