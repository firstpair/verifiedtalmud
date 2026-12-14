import VerifiedTalmud.Catalog
/-! 7b:18–21. The flag marks a finished sprinkling. Having finished he wipes his hand; before finishing, his finger. Having finished he wipes his hand on the body of the heifer; before finishing, Abaye says, on the rim of the bowl. -/
namespace Talmud.WipingTheFingerOnTheRimOfTheBowl
open Catalog

def paragraph18 : List String := ["איתיביה", "אביי", "גמר", "מלהזות", "מקנח", "ידו", "בגופה", "של", "פרה", "גמר", "אין", "לא", "גמר", "לא"]
def paragraph19 : List String := ["א\"ל", "גמר", "מקנח", "ידו", "לא", "גמר", "מקנח", "אצבעו"]
def paragraph20 : List String := ["בשלמא", "גמר", "מקנח", "ידו", "בגופה", "של", "פרה", "דכתיב", "(במדבר", "יט,", "ה)", "ושרף", "את", "הפרה", "לעיניו", "אלא", "לא", "גמר", "מקנח", "אצבעו", "במאי", "מקנח", "(דאי", "אמרת", "בגופה", "של", "פרה", "איבעי", "ליה", "למיתני", "מקנח", "ידו", "ואצבעו", "בגופה", "של", "פרה", "מדלא", "קתני", "הכי", "ש\"מ", "דלא", "בעי", "קינוח)"]
def paragraph21 : List String := ["אמר", "אביי", "בשפת", "מזרק", "כדכתיב", "(עזרא", "א,", "י)", "כפורי", "זהב", "וגו'"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev wipedPart (finished : Bool) : String := if finished then "hand" else "finger"
abbrev wipedOn (finished : Bool) : String := if finished then "body of the heifer" else "rim of the bowl"

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["איתיביה", "אביי", "גמר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 4 = ["לא", "גמר", "מקנח", "אצבעו"]) ∧
    (wipedPart true = "hand" ∧ wipedPart false = "finger") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 67).take 2 = ["בשפת", "מזרק"]) ∧
    (wipedOn true = "body of the heifer" ∧ wipedOn false = "rim of the bowl") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WipingTheFingerOnTheRimOfTheBowl
