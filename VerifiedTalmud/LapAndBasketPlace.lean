import VerifiedTalmud.Catalog
/-! 85b:6. The flags mark the place of her lap and the place of her basket. Rabbi Yoḥanan says both are acquired to her. The flags mark a husband who is not particular and a small area. A man does not mind about her lap or basket place, so it is hers. -/
namespace Talmud.LapAndBasketPlace
open Catalog

def words : List String := ["רבי", "יוחנן", "אמר", "מקום", "חיקה", "קנוי", "לה", "מקום", "קלתה", "קנוי", "לה", "אמר", "רבא", "מאי", "טעמא", "דר'", "יוחנן", "לפי", "שאין", "אדם", "מקפיד", "לא", "על", "מקום", "חיקה", "ולא", "על", "מקום", "קלתה"]

abbrev hersPlace (lap basket : Bool) := lap || basket
abbrev acquired (notParticular smallArea : Bool) := notParticular && smallArea

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rava» then decide ((words.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 8 = ["מקום", "חיקה", "קנוי", "לה", "מקום", "קלתה", "קנוי", "לה"]) ∧
    (hersPlace true b = true ∧ hersPlace l true = true ∧ hersPlace false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["לפי", "שאין", "אדם", "מקפיד"]) ∧
    (acquired true true = true ∧ acquired false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LapAndBasketPlace
