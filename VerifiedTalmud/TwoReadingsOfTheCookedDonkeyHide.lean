import VerifiedTalmud.Catalog
import VerifiedTalmud.CookedHideAndIntendedPlacenta
/-! 77a:16. Rabbi Yitzḥak bar Nappaḥa asks about boiled donkey hide. The cited teaching at 77b:2 treats cooking until edible as decisive for hide. The intention test there concerns a different item. Compare the alternatives at 77b:1–3. The cooked hide can receive food impurity, but hide is an excluded part for imparting carcass impurity. This compares the suggested readings without settling the subsequent dilemma. -/
namespace Talmud.TwoReadingsOfTheCookedDonkeyHide
open Catalog

def words : List String := ["ואינה", "מטמאה:", "בעי", "ר'", "יצחק", "בר", "נפחא", "עור", "חמור", "ששלקו", "מהו", "למאי", "אי", "לטומאת", "אוכלין", "תנינא"]

abbrev food1492 := Talmud.CookedHideAndIntendedPlacenta.foodImpure
abbrev carcass1492 := Talmud.CookedHideAndIntendedPlacenta.carcassDefiles

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 3).take 4 = ["ר'", "יצחק", "בר", "נפחא"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 7).take 9 = ["עור", "חמור", "ששלקו", "מהו", "למאי", "אי", "לטומאת", "אוכלין", "תנינא"]) ∧
    (food1492 true c i = c ∧ food1492 true c i = food1492 true c (!i)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 0).take 2 = ["ואינה", "מטמאה:"] ∧
     (words.drop 7).take 5 = ["עור", "חמור", "ששלקו", "מהו", "למאי"]) ∧
    (food1492 true true i = true ∧ carcass1492 false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoReadingsOfTheCookedDonkeyHide
