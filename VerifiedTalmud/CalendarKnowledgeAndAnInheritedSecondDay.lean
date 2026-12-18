import VerifiedTalmud.Catalog
/-! 4b:11–12. Abaye argues for Rav at 4b:10 from the messenger system. Compare certainty and uncertainty while holding a separate custom of two days fixed. The warning preserves inherited practice against future disruption. Compare observance with and without the warning where that custom exists. -/
namespace Talmud.CalendarKnowledgeAndAnInheritedSecondDay
open Catalog

def paragraph11 : List String := ["ואילו", "בטלו", "כותים", "עבדינן", "חד", "יומא", "והיכא", "דמטו", "שלוחין", "עבדינן", "חד", "יומא"]
def paragraph12 : List String := ["והשתא", "דידעינן", "בקביעא", "דירחא", "מאי", "טעמא", "עבדינן", "תרי", "יומי", "משום", "דשלחו", "מתם", "הזהרו", "במנהג", "אבותיכם", "בידיכם", "זמנין", "דגזרו", "המלכות", "גזרה", "ואתי", "לאקלקולי"]

def words : List String := paragraph11 ++ paragraph12
def context4bp10 : List String := ["אמר", "אביי", "כותיה", "דרב", "מסתברא", "דתנן", "בראשונה", "היו", "משיאין", "משואות", "משקלקלו", "הכותים", "התקינו", "שיהו", "שלוחין", "יוצאין"]
abbrev twoDays2042 (known inherited : Bool) := !known || inherited
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context4bp10.drop 1).take 1 = ["אביי"]) else
  if p = «rav» then decide ((context4bp10.drop 3).take 1 = ["דרב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 6 = ["והיכא", "דמטו", "שלוחין", "עבדינן", "חד", "יומא"]) ∧
    (twoDays2042 false h ≠ twoDays2042 true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 4 = ["והשתא", "דידעינן", "בקביעא", "דירחא"] ∧
     (words.drop 24).take 4 = ["הזהרו", "במנהג", "אבותיכם", "בידיכם"]) ∧
    (twoDays2042 k true ≠ twoDays2042 k false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.CalendarKnowledgeAndAnInheritedSecondDay
