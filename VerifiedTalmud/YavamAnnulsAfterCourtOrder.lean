import VerifiedTalmud.Catalog
/-! 74a:8–9. The first flag says levirate betrothal fully acquires her; the second that the court obliged the yavam to support her. On the view that it only displaces the rival, annulment needs some further ground. Rav Pineḥas, in Rava’s name, says every woman vows subject to her husband’s consent; once the yavam must support her, he may annul. -/
namespace Talmud.YavamAnnulsAfterCourtOrder
open Catalog

def paragraph8 : List String := ["ולר'", "אליעזר", "דאמר", "מאמר", "לב\"ש", "אין", "קונה", "אלא", "לדחות", "בצרה", "מאי", "איכא", "למימר"]
def paragraph9 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שעמד", "בדין", "ואיתחייב", "לה", "מזונות", "וכדרב", "פנחס", "משמיה", "דרבא", "דאמר", "כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת"]

def words : List String := paragraph8 ++ paragraph9
abbrev yavamMayAnnul (fullAcquisition courtOrderedSupport : Bool) : Bool := fullAcquisition || courtOrderedSupport

def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas» then decide ((words.drop 22).take 3 = ["וכדרב", "פנחס", "משמיה"]) else
  if p = «rava» then decide ((words.drop 24).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["אין", "קונה", "אלא", "לדחות", "בצרה"]) ∧
    (yavamMayAnnul false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 7 = ["כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת"]) ∧
    (yavamMayAnnul f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.YavamAnnulsAfterCourtOrder
