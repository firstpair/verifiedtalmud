import VerifiedTalmud.Catalog
/-! 63a:5–8. Treat both interpretations as live possibilities. None means that neither a vessel nor a prepared offering is uniquely determined. Given the vessel reading, exclude the competing preparation reading by the distinction between in and on. -/
namespace Talmud.TheBareVowOfAMarheshet
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "בית", "שמאי", "אומרים", "האומר", "הרי", "עלי", "מרחשת", "יהא", "מונח", "עד", "שיבא", "אליהו"]
def paragraph6 : List String := ["מספקא", "להו", "אי", "על", "שום", "כלי", "נקראו", "או", "על", "שום", "מעשיהן"]
def paragraph7 : List String := ["ובית", "הלל", "אומרים", "כלי", "היה", "במקדש", "ומרחשת", "שמה", "ודומה", "כמין", "כלבוס", "עמוק", "וכשבצק", "מונח", "בתוכו", "דומה", "כמין", "תפוחי", "הברתים", "וכמין", "בלוטי", "היוונים"]
def paragraph8 : List String := ["ואומר", "וכל", "נעשה", "במרחשת", "ועל", "מחבת", "אלמא", "על", "שום", "הכלים", "נקראו", "ולא", "על", "שום", "מעשיהם:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev resolve (vessel preparation : Bool) : Option Bool := if vessel == preparation then none else some vessel

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 13).take 1 = ["אליהו"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     (words.drop 9).take 5 = ["יהא", "מונח", "עד", "שיבא", "אליהו"] ∧
     (words.drop 16).take 9 = ["אי", "על", "שום", "כלי", "נקראו", "או", "על", "שום", "מעשיהן"]) ∧
    (resolve true true = none ∧ resolve false true = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 28).take 5 = ["כלי", "היה", "במקדש", "ומרחשת", "שמה"] ∧
     (words.drop 48).take 5 = ["וכל", "נעשה", "במרחשת", "ועל", "מחבת"] ∧
     (words.drop 54).take 8 = ["על", "שום", "הכלים", "נקראו", "ולא", "על", "שום", "מעשיהם:"]) ∧
    (resolve true p = some true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheBareVowOfAMarheshet
