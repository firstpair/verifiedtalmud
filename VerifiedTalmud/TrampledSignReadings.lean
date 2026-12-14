import VerifiedTalmud.Catalog
/-! 23a:11–14. The flags record whether a mark liable to be trampled counts as a mark and whether people pass by food. A true flag marks an owner who has despaired, shown by lamenting the loss. -/
namespace Talmud.TrampledSignReadings
open Catalog

def paragraph11 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "אי", "ס\"ד", "סבר", "ת\"ק", "סימן", "העשוי", "לידרס", "לא", "הוי", "סימן", "ומעבירין", "על", "האוכלין", "ככרות", "של", "בעל", "הבית", "ברה\"ר", "אמאי", "מכריז"]
def paragraph12 : List String := ["אלא", "אמר", "רב", "זביד", "משמיה", "דרבא", "דכולי", "עלמא", "סברי", "סימן", "העשוי", "לידרס", "הוי", "סימן", "ומעבירין", "על", "האוכלין", "והכא", "בסימן", "הבא", "מאיליו", "קא", "מיפלגי", "דתנא", "קמא", "סבר", "סימן", "הבא", "מאיליו", "לא", "הוי", "סימן", "ור\"י", "סבר", "הוי", "סימן"]
def paragraph13 : List String := ["ורבה", "אמר", "לך", "דכולי", "עלמא", "סימן", "העשוי", "לידרס", "לא", "הוי", "סימן", "ואין", "מעבירין", "על", "האוכלין", "והכא", "בסימן", "הבא", "מאיליו", "קא", "מיפלגי", "תנא", "קמא", "סבר", "סימן", "הבא", "מאיליו", "לא", "הוי", "סימן", "ור\"י", "סבר", "הוי", "סימן"]
def paragraph14 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "כללא", "דאבידתא", "כיון", "דאמר", "ווי", "לה", "לחסרון", "כיס", "מיאש", "ליה", "מינה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev zevidReading (trampleSign passFood : Bool) := trampleSign && passFood
abbrev rabbahReading (trampleSign passFood : Bool) := !trampleSign && !passFood
abbrev mustReturn (despaired : Bool) := !despaired

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 1 = ["זביד"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["דרבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 61).take 3 = ["ורבה", "אמר", "לך"]) else
  false

theorem textualCase (t p : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 34).take 8 = ["סימן", "העשוי", "לידרס", "הוי", "סימן", "ומעבירין", "על", "האוכלין"]) ∧
    (zevidReading t p = true → rabbahReading t p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 104).take 7 = ["ווי", "לה", "לחסרון", "כיס", "מיאש", "ליה", "מינה"]) ∧
    (mustReturn d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TrampledSignReadings
