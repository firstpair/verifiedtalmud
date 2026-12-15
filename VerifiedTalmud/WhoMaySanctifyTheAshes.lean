import VerifiedTalmud.Catalog
/-! 43a:8–9. The mishna: all are fit except a deaf-mute, an imbecile and a minor; Rabbi Yehuda qualifies a minor and disqualifies a woman. The flags mark Rabbi Yehuda’s view, a minor and a woman. Those unfit for gathering the ashes are unfit for sanctifying, and those fit for gathering are fit for sanctifying: a minor is unfit, a woman fit. -/
namespace Talmud.WhoMaySanctifyTheAshes
open Catalog

def paragraph8 : List String := ["תנן", "התם", "הכל", "כשרין", "לקדש", "חוץ", "מחרש", "שוטה", "וקטן", "ר'", "יהודה", "מכשיר", "בקטן", "ופוסל", "באשה", "ובאנדרוגינוס"]
def paragraph9 : List String := ["מאי", "טעמא", "דרבנן", "דכתיב", "(במדבר", "יט,", "יז)", "ולקחו", "לטמא", "מעפר", "שריפת", "החטאת", "הנך", "דפסלי", "לך", "באסיפה", "פסלי", "לך", "בקידוש", "והנך", "דאכשרי", "לך", "באסיפה", "אכשרי", "לך", "בקידוש"]

def words : List String := paragraph8 ++ paragraph9
abbrev fitToSanctify (yehuda minor woman : Bool) : Bool := if minor then yehuda else if woman then !yehuda else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["יהודה", "מכשיר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["מכשיר", "בקטן", "ופוסל", "באשה"]) ∧
    (fitToSanctify true true false = true ∧ fitToSanctify true false true = false ∧ fitToSanctify true false false = true ∧ fitToSanctify y false false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 7 = ["הנך", "דפסלי", "לך", "באסיפה", "פסלי", "לך", "בקידוש"]) ∧
    (fitToSanctify false true false = false ∧ fitToSanctify false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoMaySanctifyTheAshes
