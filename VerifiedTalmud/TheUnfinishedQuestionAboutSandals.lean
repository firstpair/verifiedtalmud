import VerifiedTalmud.Catalog
/-! 78a:14. The noun is followed by a construct particle. The next page completes the question with cork and Yom Kippur. Holding the day’s restriction fixed leaves the classification of the sandal decisive. Compare a material counted as footwear with one outside the category. The difference matters only where the footwear restriction applies. This models the question before testimony is given. -/
namespace Talmud.TheUnfinishedQuestionAboutSandals
open Catalog

def words : List String := ["ותו", "קא", "מבעיא", "להו", "מהו", "לצאת", "בסנדל", "של"]

abbrev barred972 (fastRestriction countsAsShoe : Bool) := fastRestriction && countsAsShoe

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["ותו", "קא", "מבעיא", "להו", "מהו", "לצאת", "בסנדל", "של"]) ∧
    (barred972 true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    ((words.drop 4).take 4 = ["מהו", "לצאת", "בסנדל", "של"]) ∧
    (barred972 r true ≠ barred972 r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheUnfinishedQuestionAboutSandals
