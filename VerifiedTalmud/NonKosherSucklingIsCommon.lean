import VerifiedTalmud.Catalog
/-! 116b:2–4. The first flag says the doubtful source is common, the second that the kid was bought from a gentile. Rav Huna sets the mishna in a kid bought from a gentile; a Jew’s own animal raises no concern. A tereifa is uncommon, while a non-kosher animal is common, so only suckling from a non-kosher animal is a concern in a kid bought from a gentile. -/
namespace Talmud.NonKosherSucklingIsCommon
open Catalog

def paragraph2 : List String := ["גמ׳", "אטו", "קבת", "עובד", "כוכבים", "לאו", "נבלה", "היא", "אמר", "רב", "הונא", "הכא", "בלוקח", "גדי", "מן", "העובד", "כוכבים", "עסקינן", "וחיישינן", "שמא", "ינק", "מן", "הטרפה"]
def paragraph3 : List String := ["ומי", "חיישינן", "שמא", "ינק", "מן", "הטרפה", "והתנן", "לוקחים", "ביצים", "מן", "העובדי", "כוכבים", "ואין", "חוששין", "לא", "משום", "נבלה", "ולא", "משום", "טרפה", "אלא", "אימא", "חיישינן", "שמא", "ינק", "מן", "הטמאה"]
def paragraph4 : List String := ["ומאי", "שנא", "טרפה", "דלא", "חיישינן", "ומאי", "שנא", "טמאה", "דחיישינן", "טרפה", "לא", "שכיחא", "טמאה", "שכיחא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev concern (common gentileKid : Bool) : Bool := common && gentileKid

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 11).take 7 = ["הכא", "בלוקח", "גדי", "מן", "העובד", "כוכבים", "עסקינן"]) ∧
    (concern c false = false ∧ concern c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 59).take 5 = ["טרפה", "לא", "שכיחא", "טמאה", "שכיחא"]) ∧
    (concern true true = true ∧ concern false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonKosherSucklingIsCommon
