import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8a:13–14. A true flag marks his practice of six long blessings when he came to Babylonia. The paragraph rules that the halakha does not follow him. The flag records distress, here the pain of the child. Rav Ḥaviva recited the formula and the ruling does not follow him. -/
namespace Talmud.SixLongBlessingsRejected
open Catalog

def paragraph13 : List String := ["רבינא", "איעסק", "ליה", "לבריה", "בי", "רב", "חביבא", "ובריך", "משעת", "אירוסין", "אמר", "קים", "לי", "בגוייהו", "דלא", "הדרי", "בהו", "לא", "אסתייע", "מילתא", "והדרי", "בהו", "רב", "תחליפא", "בר", "מערבא", "איקלע", "לבבל", "בריך", "שית", "אריכתא", "ולית", "הלכתא", "כוותיה"]
def paragraph14 : List String := ["רב", "חביבא", "איקלע", "לבי", "מהולא", "בריך", "שהשמחה", "במעונו", "ולית", "הלכתא", "כוותיה", "משום", "דטרידי", "דאית", "ליה", "צערא", "לינוקא"]

def words : List String := paragraph13 ++ paragraph14
abbrev followed (isReportedPractice : Bool) := !isReportedPractice
abbrev joyFormula (distress : Bool) := !distress

def inPassage (p : Person) : Bool :=
  if p = «rav-tahlifa-b-maarava» then decide ((words.drop 23).take 3 = ["תחליפא", "בר", "מערבא"]) else
  if p = «rav-haviva» then decide ((words.drop 5).take 2 = ["רב", "חביבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 28).take 6 = ["בריך", "שית", "אריכתא", "ולית", "הלכתא", "כוותיה"]) ∧
    (followed p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 39).take 6 = ["בריך", "שהשמחה", "במעונו", "ולית", "הלכתא", "כוותיה"] ∧
     (words.drop 47).take 4 = ["דאית", "ליה", "צערא", "לינוקא"]) ∧
    (joyFormula d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SixLongBlessingsRejected
