import VerifiedTalmud.Catalog
/-! 4b:1. The first flag marks one of the three cases Rava lists, the second a dispute with Rabbi Yoḥanan. Ordinarily the halakha follows Rabbi Yoḥanan; in these three it follows Rav, whether lenient or strict. In a dispute of Rav and Rabbi Yoḥanan the default is Rabbi Yoḥanan; in the three cases Rava names it is Rav. -/
namespace Talmud.RavPrevailsInTheseThree
open Catalog

def words : List String := ["איכו", "השתא", "אשתלאי", "ואמרי", "לך", "רב", "ורבי", "יוחנן", "הלכה", "כרבי", "יוחנן", "הא", "אמר", "רבא", "הלכתא", "כותיה", "דרב", "בהני", "תלת", "בין", "לקולא", "בין", "לחומרא"]

abbrev followRav (oneOfTheThree againstYochanan : Bool) := oneOfTheThree || !againstYochanan
def rulingFollows (inTheThree : Bool) : Person := if inTheThree then «rav» else «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["ואמרי", "לך", "רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["ורבי", "יוחנן", "הלכה"]) else
  if p = «rava» then decide ((words.drop 12).take 3 = ["אמר", "רבא", "הלכתא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 9 = ["הלכתא", "כותיה", "דרב", "בהני", "תלת", "בין", "לקולא", "בין", "לחומרא"]) ∧
    (followRav true a = true ∧ followRav false true = false ∧ followRav false false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["רב", "ורבי", "יוחנן", "הלכה", "כרבי", "יוחנן"]) ∧
    (rulingFollows false = «rabbi-yochanan-b-napacha» ∧ rulingFollows true = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavPrevailsInTheseThree
