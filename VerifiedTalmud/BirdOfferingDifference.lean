import VerifiedTalmud.Catalog
/-! 65b:5–8. True records a pause at the second organ of a bird burnt offering. The other party to the dispute is named only by abbreviation and is not modeled. False records the requirement to cut most of the flesh. Rabbi Zeira and Rabbi Shmuel bar Rav Yitzḥak are said to have divided in the same way, without saying who held which view. -/
namespace Talmud.BirdOfferingDifference
open Catalog

def paragraph5 : List String := ["רבא", "אמר", "שהייה", "בסימן", "שני", "בעולת", "העוף", "מעכב", "איכא", "בינייהו", "תנא", "קמא", "סבר", "שהייה", "בסימן", "שני", "בעולת", "העוף", "לא", "מעכב", "ואע\"ג", "דשהייה", "קא", "עביד", "מעשה", "עולה", "בחטאת"]
def paragraph6 : List String := ["ורבי", "אלעזר", "בר\"ש", "סבר", "מעכב", "וכיון", "דשהייה", "מחתך", "בשר", "בעלמא", "הוא"]
def paragraph7 : List String := ["אביי", "אמר", "רוב", "בשר", "מעכב", "איכא", "בינייהו"]
def paragraph8 : List String := ["ובפלוגתא", "דר'", "זירא", "ור'", "שמואל", "בר", "רב", "יצחק", "חד", "אמר", "שהייה", "בסימן", "שני", "בעולת", "העוף", "מעכב", "איכא", "בינייהו", "וחד", "אמר", "רוב", "בשר", "מעכב", "איכא", "בינייהו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev pauseIsTheIssue (p : Person) : Option Bool := if p = «rava» then some true else if p = «abaye» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «abaye» then decide ((words.drop 38).take 2 = ["אביי", "אמר"]) else
  if p = «rav-zera» then decide ((words.drop 47).take 1 = ["זירא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 49).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 0).take 10 = ["רבא", "אמר", "שהייה", "בסימן", "שני", "בעולת", "העוף", "מעכב", "איכא", "בינייהו"]) ∧
    (pauseIsTheIssue «rava» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 38).take 7 = ["אביי", "אמר", "רוב", "בשר", "מעכב", "איכא", "בינייהו"]) ∧
    (pauseIsTheIssue «abaye» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdOfferingDifference
