import VerifiedTalmud.Catalog
/-! 30b:5. The function gives who can make new ones: Rav Ashi. Ravina, speaking to him, is taken as ravina-(i) (assumed). The first flag says the handle was put in boiling water, the second that the blade was treated. Rav Ashi puts the handles in clay, the blades in fire, then the handles in boiling water; both steps are needed. -/
namespace Talmud.RavAshiOnKnivesForPassover
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "הני", "סכיני", "בפסחא", "היכי", "עבדינן", "להו", "אמר", "ליה", "לדידי", "חדתא", "קא", "עבדינן", "אמר", "ליה", "תינח", "מר", "דאפשר", "ליה", "דלא", "אפשר", "ליה", "מאי", "אמר", "ליה", "אנא", "כעין", "חדתא", "קאמינא", "קתייהו", "בטינא", "ופרזלייהו", "בנורא", "והדר", "מעיילנא", "לקתייהו", "ברותחין", "והלכתא", "אידי", "ואידי", "ברותחין", "ובכלי", "ראשון"]

abbrev makesNew (canAfford : Bool) : Option Person := if canAfford then some «rav-ashi» else none
abbrev ready (handleBoiled bladeTreated : Bool) : Bool := handleBoiled && bladeTreated

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 4 = ["לדידי", "חדתא", "קא", "עבדינן"]) ∧
    (makesNew true = some «rav-ashi» ∧ makesNew false = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 2 = ["ופרזלייהו", "בנורא"]) ∧
    (ready true b = b ∧ ready false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavAshiOnKnivesForPassover
