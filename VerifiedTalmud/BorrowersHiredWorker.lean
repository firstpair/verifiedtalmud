import VerifiedTalmud.Catalog
/-! 104a:7–10. As Rav Ḥisda said: the agent is the lender’s own hired worker or employee. An agent appointed by the victim counts; one appointed by the robber does not. -/
namespace Talmud.BorrowersHiredWorker
open Catalog

def paragraph7 : List String := ["כדאמר", "רב", "חסדא", "בשכירו", "ולקיטו", "הכא", "נמי", "בשכירו", "ולקיטו"]
def paragraph8 : List String := ["תנן", "לא", "יתן", "לא", "לבנו", "ולא", "לשלוחו", "האי", "שלוחו", "היכי", "דמי", "אי", "דלא", "עשאו", "בעדים", "מנא", "ידעינן", "אלא", "לאו", "דעשאו", "בעדים", "תרגמא", "רב", "חסדא", "בשכירו", "ולקיטו"]
def paragraph9 : List String := ["אבל", "שליח", "שעשאו", "בעדים", "מאי", "הכי", "נמי", "דהוי", "שליח", "אדתני", "סיפא", "אבל", "נותן", "הוא", "לשליח", "בית", "דין", "לפלוג", "וליתני", "בדידיה", "שליח", "שעשאו", "בעדים", "הכי", "נמי", "דהוי", "שליח"]
def paragraph10 : List String := ["אמרי", "לא", "פסיקא", "ליה", "שליח", "ב\"ד", "לא", "שנא", "עשאו", "נגזל", "ולא", "שנא", "עשאו", "גזלן", "הוי", "שליח", "פסיקא", "ליה", "שליח", "שעשאו", "בעדים", "דכי", "עשאו", "נגזל", "הוא", "דהוי", "שליח", "עשאו", "גזלן", "לא", "הוי", "שליח", "לא", "פסיקא", "ליה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev returnComplete (sentWithAgent hiredOrEmployee : Bool) := sentWithAgent && hiredOrEmployee
abbrev robberDischarged (givenToAgent appointedByVictim : Bool) := !givenToAgent || appointedByVictim

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["כדאמר", "רב", "חסדא", "בשכירו", "ולקיטו"]) ∧
    (returnComplete true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 83).take 11 = ["דכי", "עשאו", "נגזל", "הוא", "דהוי", "שליח", "עשאו", "גזלן", "לא", "הוי", "שליח"]) ∧
    (robberDischarged true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BorrowersHiredWorker
