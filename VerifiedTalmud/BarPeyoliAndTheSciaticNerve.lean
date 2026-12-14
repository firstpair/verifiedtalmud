import VerifiedTalmud.Catalog
/-! 96a:7–9. The flags record that he scraped away all the flesh and that he was taught according to Rabbi Yehuda, who requires only enough to fulfil the removal. The flags record that he removed the part required by Torah law and the part required by rabbinic law. -/
namespace Talmud.BarPeyoliAndTheSciaticNerve
open Catalog

def paragraph7 : List String := ["גמ׳", "בר", "פיולי", "הוה", "קאי", "קמיה", "דשמואל", "וקא", "מנקר", "אטמא", "הוה", "קא", "גאים", "ליה", "א\"ל", "חות", "ביה", "טפי", "השתא", "לא", "חזיתך", "ספיתא", "לי", "איסורא"]
def paragraph8 : List String := ["אירתת", "נפל", "סכינא", "מידיה", "א\"ל", "לא", "תירתת", "דאורי", "לך", "כרבי", "יהודה", "אורי", "לך"]
def paragraph9 : List String := ["אמר", "רב", "ששת", "מאי", "דשקל", "בר", "פיולי", "דאורייתא", "לרבי", "יהודה", "מכלל", "דשייר", "דרבנן", "לר'", "יהודה", "אלא", "דאורי", "ליה", "כמאן", "אורי", "ליה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev compliant (scrapedAll yehudaView : Bool) := scrapedAll || yehudaView
abbrev rabbinicLeft (torahDone rabbinicDone : Bool) := torahDone && !rabbinicDone

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 3 = ["קמיה", "דשמואל", "וקא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 4 = ["דאורי", "לך", "כרבי", "יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 37).take 4 = ["אמר", "רב", "ששת", "מאי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 31).take 6 = ["דאורי", "לך", "כרבי", "יהודה", "אורי", "לך"]) ∧
    (compliant false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (t r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 47).take 3 = ["מכלל", "דשייר", "דרבנן"]) ∧
    (rabbinicLeft t r = true ↔ t = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.BarPeyoliAndTheSciaticNerve
