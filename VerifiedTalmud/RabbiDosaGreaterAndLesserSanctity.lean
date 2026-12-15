import VerifiedTalmud.Catalog
/-! 26b:17. Rabbi Dosa says one blesses “who distinguishes between greater sanctity and lesser sanctity”. The flag marks a Shabbat that ends into a Festival. The catalog entry rabbi-dosa is used as the Hebrew writes him. The Gemara rules that the halakha does not follow him. The first flag marks that the halakha follows the minority formula, the second the formula itself; without the first it is not practiced. -/
namespace Talmud.RabbiDosaGreaterAndLesserSanctity
open Catalog

def words : List String := ["רבי", "דוסא", "אומר", "בין", "קדש", "חמור", "לקדש", "הקל:", "ולית", "הלכתא", "כותיה"]

abbrev greaterLesser (p : Person) (shabbatIntoFestival : Bool) : Bool := decide (p = «rabbi-dosa») && shabbatIntoFestival
abbrev practiced (halakhaFollows minorityFormula : Bool) : Bool := halakhaFollows && minorityFormula

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 0).take 2 = ["רבי", "דוסא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 0).take 7 = ["רבי", "דוסא", "אומר", "בין", "קדש", "חמור", "לקדש"]) ∧
    (greaterLesser «rabbi-dosa» s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 8).take 3 = ["ולית", "הלכתא", "כותיה"]) ∧
    (practiced false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbiDosaGreaterAndLesserSanctity
