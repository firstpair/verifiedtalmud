import VerifiedTalmud.Catalog
/-! 95a:3–4. Code each Tanna by whether he requires the shearings and offspring to be paid. Rabbi Meir does; Rabbi Yehuda returns the stolen item as it is, and Rabbi Shimon assesses it at its value when stolen. The first flag marks that a change acquires the item, the second that the Sages impose a penalty. Rabbi Meir returns the item as it is either because a change does not acquire, or because, though it acquires, the robber is penalized. -/
namespace Talmud.ShearingsAndOffspringOfTheStolenAnimal
open Catalog

def paragraph3 : List String := ["גזל", "פרה", "מעוברת", "וילדה", "וכו':", "תנו", "רבנן", "הגוזל", "רחל", "וגזזה", "פרה", "וילדה", "משלם", "אותה", "ואת", "גיזותיה", "ואת", "ולדותיה", "דברי", "רבי", "מאיר", "ר'", "יהודה", "אומר", "גזילה", "חוזרת", "בעיניה", "רבי", "שמעון", "אומר", "רואין", "אותה", "כאילו", "היא", "שומא", "אצלו", "בכסף"]
def paragraph4 : List String := ["איבעיא", "להו", "מאי", "טעמיה", "דרבי", "מאיר", "משום", "דקסבר", "שינוי", "במקומו", "עומד", "או", "דילמא", "בעלמא", "שינוי", "קונה", "והכא", "קנסא", "הוא", "דקא", "קניס"]

def words : List String := paragraph3 ++ paragraph4
abbrev returnsShearings (p : Person) : Bool := if p = «rabbi-meir» then true else false
abbrev returnsAsIs (changeAcquires penalty : Bool) := !changeAcquires || penalty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 6 = ["משלם", "אותה", "ואת", "גיזותיה", "ואת", "ולדותיה"]) ∧
    (returnsShearings «rabbi-meir» = true ∧ returnsShearings «rabbi-yehudah-b-ilai» = false ∧ returnsShearings «shimon-bar-yochai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 8 = ["שינוי", "במקומו", "עומד", "או", "דילמא", "בעלמא", "שינוי", "קונה"]) ∧
    (returnsAsIs false p = true ∧ returnsAsIs true true = true ∧ returnsAsIs true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShearingsAndOffspringOfTheStolenAnimal
