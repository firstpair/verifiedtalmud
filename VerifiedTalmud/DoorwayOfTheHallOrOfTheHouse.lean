import VerifiedTalmud.Catalog
/-! 2a:10–11. In this alternative explanation keep the sanctities distinct. True selects Yehuda, false the Sages. Test the Sages’ shorter hypothetical wording against the phrase with House. -/
namespace Talmud.DoorwayOfTheHallOrOfTheHouse
open Catalog

def paragraph10 : List String := ["ואיבעית", "אימא", "לר'", "יהודה", "נמי", "קדושת", "אולם", "לחוד", "וקדושת", "היכל", "לחוד", "והכא", "היינו", "טעמא", "דרבי", "יהודה", "דכתיב", "אל", "פתח", "אולם", "הבית"]
def paragraph11 : List String := ["ורבנן", "אי", "הוה", "כתב", "אל", "פתח", "אולם", "כדקאמרת", "השתא", "דכתיב", "אל", "פתח", "אולם", "הבית", "הבית", "הפתוח", "לאולם"]

def words : List String := paragraph10 ++ paragraph11
abbrev hallReading (yehuda houseWord : Bool) := yehuda || !houseWord

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["קדושת", "אולם", "לחוד", "וקדושת", "היכל", "לחוד"] ∧
     (words.drop 14).take 7 = ["דרבי", "יהודה", "דכתיב", "אל", "פתח", "אולם", "הבית"] ∧
     (words.drop 35).take 3 = ["הבית", "הפתוח", "לאולם"]) ∧
    (hallReading y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 8 = ["ורבנן", "אי", "הוה", "כתב", "אל", "פתח", "אולם", "כדקאמרת"] ∧
     (words.drop 29).take 6 = ["השתא", "דכתיב", "אל", "פתח", "אולם", "הבית"]) ∧
    (hallReading false h = hallReading true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DoorwayOfTheHallOrOfTheHouse
