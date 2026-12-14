import VerifiedTalmud.Catalog
/-! 29a:18–19. A true flag marks a sacrificial animal, where the blood itself is needed. Rav Pappa infers that the first clause concerns non-sacred animals. A true flag means the act is judged after the fact. -/
namespace Talmud.VeinsAndTwoHeads
open Catalog

def paragraph18 : List String := ["רב", "פפא", "אמר", "רישא", "בחולין", "מהכא", "דקתני", "רבי", "יהודה", "אומר", "עד", "שישחוט", "את", "הורידין", "ופליגי", "רבנן", "עליה", "אי", "אמרת", "בשלמא", "בחולין", "שפיר", "אלא", "אי", "אמרת", "בקדשים", "אמאי", "פליגי", "רבנן", "עליה", "הוא", "עצמו", "לדם", "הוא", "צריך"]
def paragraph19 : List String := ["רב", "אשי", "אמר", "סיפא", "בקדשים", "מהכא", "דקתני", "השוחט", "שני", "ראשין", "כאחד", "שחיטתו", "כשרה", "השוחט", "דיעבד", "אין", "לכתחלה", "לא"]

def words : List String := paragraph18 ++ paragraph19
abbrev rabbisDisagree (sacred : Bool) := !sacred
abbrev valid (afterFact : Bool) := afterFact

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rav-ashi» then decide ((words.drop 35).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 4 = ["עד", "שישחוט", "את", "הורידין"]) ∧
    (rabbisDisagree s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 5 = ["השוחט", "דיעבד", "אין", "לכתחלה", "לא"]) ∧
    (valid a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.VeinsAndTwoHeads
