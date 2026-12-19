import VerifiedTalmud.Catalog
/-! 56b:11–14. Rava’s case is a qualitative claim about adequate sowing, distinguished from an explicit short count. Apply the same provisional classification to the price-discrepancy and partial-admission oath questions. The proof states consequences of a common assumption. Assume the omer has just been brought. Compare the ordinary rooting rule with the possibility that previously harvested grain is still loose even though resown. The question in the next line is left standing. -/
namespace Talmud.SeedInTheSoilBeforeTheOmer
open Catalog

def paragraph11 : List String := ["אלא", "דאמר", "איהו", "שדאי", "בה", "כדאבעי", "לה", "ואיגלאי", "מילתא", "דלא", "שדא", "בה", "כדאבעי", "לה", "יש", "להם", "אונאה", "או", "אין", "להם", "אונאה", "כמאן", "דשדי", "בכדא", "דמיין", "ויש", "להם", "אונאה", "או", "דלמא", "בטלינהו", "אגב", "ארעא"]
def paragraph12 : List String := ["נשבעין", "עליהן", "או", "אין", "נשבעין", "עליהן", "כמאן", "דשדיין", "בכדא", "דמיין", "ונשבעין", "עליהן", "או", "דלמא", "בטלינהו", "אגב", "ארעא", "ואין", "נשבעין", "עליהן"]
def paragraph13 : List String := ["עומר", "מתירן", "או", "אין", "עומר", "מתירן", "היכי", "דמי", "אי", "דאשרוש", "תנינא", "אי", "דלא", "אשרוש", "תנינא", "דתנן", "אם", "השרישו", "קודם", "לעומר", "עומר", "מתירן", "ואם", "לאו", "אסורין", "עד", "שיבא", "עומר", "הבא"]
def paragraph14 : List String := ["לא", "צריכא", "דחצדינהו", "וזרעינהו", "קודם", "לעומר", "ואתא", "ליה", "עומר", "וחליף", "עילוייהו", "ולא", "אשרוש", "קודם", "לעומר"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context56bp9 : List String := ["בעי", "רבא", "חטין", "וזרען", "בקרקע", "מהו", "יש", "להם", "אונאה", "או", "אין", "להם", "אונאה", "כמאן", "דשדיין", "בכדא", "דמיין", "ויש", "להם", "אונאה", "או", "דלמא", "בטלינהו", "על", "גב", "ארעא"]
def context57ap1 : List String := ["מהו", "למינקט", "ומיכל", "מינייהו", "כמאן", "דשדיין", "בכדא", "דמי", "ושרינהו", "עומר", "או", "דלמא", "בטלינהו", "אגב", "ארעא", "תיקו"]
def civil (integrated : Bool) := (!integrated, !integrated)
def permitted (priorGrain rooted integrated : Bool) := rooted || (priorGrain && !integrated)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context56bp9.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["שדאי", "בה", "כדאבעי", "לה"] ∧
     (words.drop 28).take 5 = ["או", "דלמא", "בטלינהו", "אגב", "ארעא"] ∧
     (words.drop 33).take 6 = ["נשבעין", "עליהן", "או", "אין", "נשבעין", "עליהן"]) ∧
    (civil i = (true, true) ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 69).take 4 = ["אם", "השרישו", "קודם", "לעומר"] ∧
     (words.drop 84).take 4 = ["דחצדינהו", "וזרעינהו", "קודם", "לעומר"] ∧
     (words.drop 93).take 4 = ["ולא", "אשרוש", "קודם", "לעומר"]) ∧
    (((context57ap1.drop 4).take 12 = ["כמאן", "דשדיין", "בכדא", "דמי", "ושרינהו", "עומר", "או", "דלמא", "בטלינהו", "אגב", "ארעא", "תיקו"]) ∧ (permitted p r false ≠ permitted p r true ↔ p = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.SeedInTheSoilBeforeTheOmer
