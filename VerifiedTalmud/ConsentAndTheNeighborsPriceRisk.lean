import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 108a:10–12. Ravina accepts verbal assent. The sages of Nehardea require a formal act and the conclusion adopts their view. Assume the neighbor otherwise holds the right. Assume verbal assent and an otherwise qualifying purchase. Treat both appreciation and depreciation as a change c. The neighbor bears it while the right remains. -/
namespace Talmud.ConsentAndTheNeighborsPriceRisk
open Catalog

def paragraph10 : List String := ["נהרדעי", "אמרי", "אפילו", "משום", "דינא", "דבר", "מצרא", "מסלקינן", "ליה", "משום", "שנאמר", "(דברים", "ו,", "יח)", "ועשית", "הישר", "והטוב", "בעיני", "ה'"]
def paragraph11 : List String := ["אתא", "אימליך", "ביה", "אמר", "ליה", "איזיל", "איזבון", "ואמר", "ליה", "זיל", "זבון", "צריך", "למיקנא", "מיניה", "או", "לא", "רבינא", "אמר", "לא", "צריך", "למיקנא", "מיניה", "נהרדעי", "אמרי", "צריך", "למיקנא", "מיניה", "והלכתא", "צריך", "למיקנא", "מיניה"]
def paragraph12 : List String := ["השתא", "דאמרת", "צריך", "למיקנא", "מיניה", "אי", "לא", "קנו", "מיניה", "אייקור", "וזול", "ברשותיה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev released1951 (requireAct assent act : Bool) := assent && (!requireAct || act)

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 35).take 1 = ["רבינא"]) else
  false

theorem textualCase (a k : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 28).take 2 = ["זיל", "זבון"] ∧
     (words.drop 35).take 6 = ["רבינא", "אמר", "לא", "צריך", "למיקנא", "מיניה"] ∧
     (words.drop 41).take 5 = ["נהרדעי", "אמרי", "צריך", "למיקנא", "מיניה"]) ∧
    (released1951 true a k ≠ released1951 false a k ↔ a = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

theorem consequence (k c : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 46).take 4 = ["והלכתא", "צריך", "למיקנא", "מיניה"] ∧
     (words.drop 55).take 7 = ["אי", "לא", "קנו", "מיניה", "אייקור", "וזול", "ברשותיה"]) ∧
    ((!released1951 true true k && c) = true ↔ k = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> decide

end Talmud.ConsentAndTheNeighborsPriceRisk
