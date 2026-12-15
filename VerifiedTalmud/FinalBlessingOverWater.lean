import VerifiedTalmud.Catalog
/-! 44b:1. Items: 0 egg and meat, 1 vegetables, 2 water. View 0 is the statement Rav Yitzḥak bar Avdimi reports in the name of “our teacher”, which covers egg and meat but not vegetables; view 1 is Rabbi Yitzḥak, who includes vegetables. Plain Rabbi Yitzḥak is taken to be rabbi-yitzhak. View 2 is Rav Pappa, who requires the blessing even after water, which Rabbi Yitzḥak excluded. -/
namespace Talmud.FinalBlessingOverWater
open Catalog

def words : List String := ["אמר", "רב", "יצחק", "בר", "אבדימי", "משום", "רבינו", "על", "הביעא", "ועל", "מיני", "קופרא", "בתחלה", "מברך", "שהכל", "ולבסוף", "בורא", "נפשות", "רבות", "וכו'", "אבל", "ירקא", "לא", "ור'", "יצחק", "אמר", "אפילו", "ירקא", "אבל", "מיא", "לא", "ורב", "פפא", "אמר", "אפילו", "מיא"]

abbrev finalBlessing (view item : Nat) : Bool := decide (item ≤ view)

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 1).take 4 = ["רב", "יצחק", "בר", "אבדימי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 23).take 2 = ["ור'", "יצחק"]) else
  if p = «rav-pappa» then decide ((words.drop 31).take 2 = ["ורב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 20).take 3 = ["אבל", "ירקא", "לא"]) ∧
    (finalBlessing 0 1 = false ∧ finalBlessing 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 31).take 5 = ["ורב", "פפא", "אמר", "אפילו", "מיא"]) ∧
    (finalBlessing 2 2 = true ∧ finalBlessing 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FinalBlessingOverWater
