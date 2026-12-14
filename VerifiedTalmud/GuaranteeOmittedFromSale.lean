import VerifiedTalmud.Catalog
/-! 14a:9–10. The second flag marks a loan document, where omission is a scribal error. In a sale it is not. Abaye lets him litigate because the loss returns to him. -/
namespace Talmud.GuaranteeOmittedFromSale
open Catalog

def paragraph9 : List String := ["כי", "ההיא", "דאבוה", "בר", "איהי", "זבין", "עליתא", "מאחתיה", "אתא", "בעל", "חוב", "טרפא", "מיניה", "אתא", "לקמיה", "דמר", "שמואל", "אמר", "ליה", "כתבה", "לך", "אחריות", "אמר", "ליה", "לא", "אמר", "ליה", "אם", "כן", "זיל", "לשלמא", "א\"ל", "והא", "מר", "הוא", "דאמר", "אחריות", "טעות", "סופר", "הוא", "א\"ל", "הני", "מילי", "בשטרי", "הלואה", "אבל", "בשטרי", "מקח", "וממכר", "לא", "דעביד", "אינש", "דזבין", "ארעא", "ליומיה"]
def paragraph10 : List String := ["אמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "באחריות", "ובא", "בעל", "חוב", "דראובן", "וקא", "טריף", "ליה", "מיניה", "דינא", "הוא", "דאזיל", "ראובן", "ומשתעי", "דינא", "בהדיה", "ולא", "מצי", "א\"ל", "לאו", "בעל", "דברים", "דידי", "את", "דא\"ל", "דמפקת", "מיניה", "עלי", "דידי", "הדר"]

def words : List String := paragraph9 ++ paragraph10
abbrev guaranteed (written loanDocument : Bool) := written || loanDocument
abbrev sellerStanding (written loanDocument : Bool) := guaranteed written loanDocument

def inPassage (p : Person) : Bool :=
  if p = «avuah-b-ihi» then decide ((words.drop 2).take 3 = ["דאבוה", "בר", "איהי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 2 = ["דמר", "שמואל"]) else
  if p = «abaye» then decide ((words.drop 55).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «avuah-b-ihi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 9 = ["הני", "מילי", "בשטרי", "הלואה", "אבל", "בשטרי", "מקח", "וממכר", "לא"]) ∧
    (guaranteed false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «avuah-b-ihi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 86).take 5 = ["דמפקת", "מיניה", "עלי", "דידי", "הדר"]) ∧
    (sellerStanding true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GuaranteeOmittedFromSale
