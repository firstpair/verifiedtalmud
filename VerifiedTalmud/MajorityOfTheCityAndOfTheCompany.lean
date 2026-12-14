import VerifiedTalmud.Catalog
/-! 15a:3–5. The flags mark a majority of the city and a majority of the passing company. The company’s majority alone is not followed. One follows the city’s majority only when the company’s majority agrees with it; neither alone suffices, lest the company’s majority be confused with the city’s. -/
namespace Talmud.MajorityOfTheCityAndOfTheCompany
open Catalog

def paragraph3 : List String := ["כי", "הא", "דכי", "אתא", "רב", "דימי", "אמר", "זעירי", "א\"ר", "חנינא", "ואמרי", "לה", "אמר", "זעירי", "אמר", "ר'", "חנינא", "הולכין", "אחר", "רוב", "העיר", "ואין", "הולכין", "אחר", "רוב", "סיעה"]
def paragraph4 : List String := ["כלפי", "לייא", "הני", "ניידי", "והני", "קביעי", "וקיימי"]
def paragraph5 : List String := ["אלא", "הולכין", "אחר", "רוב", "העיר", "והוא", "דאיכא", "רוב", "סיעה", "בהדה", "ואין", "הולכין", "אחר", "רוב", "העיר", "גרידתא", "ולא", "אחר", "רוב", "סיעה", "גרידתא", "מ\"ט", "גזרה", "רוב", "סיעה", "אטו", "רוב", "העיר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev followed (cityMajority companyMajority : Bool) := cityMajority && companyMajority

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 4).take 2 = ["רב", "דימי"]) else
  if p = «zeiri» then decide ((words.drop 6).take 2 = ["אמר", "זעירי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 15).take 2 = ["ר'", "חנינא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 21).take 5 = ["ואין", "הולכין", "אחר", "רוב", "סיעה"]) ∧
    (followed c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 38).take 5 = ["והוא", "דאיכא", "רוב", "סיעה", "בהדה"]) ∧
    (followed true true = true ∧ followed true false = false ∧ followed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MajorityOfTheCityAndOfTheCompany
