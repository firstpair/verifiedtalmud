import VerifiedTalmud.Catalog
/-! 58a:10–12. A mishna: a betrothed woman and one awaiting levirate marriage neither drink nor take a ketubba. The flags mark a betrothed woman and a husband free of sin. The waters test the wife only when the husband is free of sin, and he who lived with her after warning is not; so the case must be a wedding canopy without intercourse. -/
namespace Talmud.WaterTestsOnlyACleanHusband
open Catalog

def paragraph10 : List String := ["אמר", "רב", "עמרם", "הא", "מילתא", "אמר", "לן", "רב", "ששת", "ואנהרינהו", "לעיינין", "ממתניתין", "יש", "חופה", "לפסולות", "ותנא", "תונא", "אמן", "שלא", "שטיתי", "ארוסה", "ונשואה", "שומרת", "יבם", "וכנוסה"]
def paragraph11 : List String := ["האי", "ארוסה", "היכי", "דמי", "אילימא", "דקני", "לה", "כשהיא", "ארוסה", "וקא", "משקה", "לה", "כשהיא", "ארוסה", "ארוסה", "בת", "משתיא", "היא", "והא", "תנן", "ארוסה", "ושומרת", "יבם", "לא", "שותות", "ולא", "נוטלות", "כתובה"]
def paragraph12 : List String := ["אלא", "דקני", "לה", "כשהיא", "ארוסה", "ואיסתתרה", "וקמשקה", "לה", "כשהיא", "נשואה", "מי", "בדקי", "לה", "מיא", "והתניא", "(במדבר", "ה,", "לא)", "ונקה", "האיש", "מעון", "בזמן", "שהאיש", "מנוקה", "מעון", "המים", "בודקין", "את", "אשתו", "אין", "האיש", "מנוקה", "מעון", "אין", "המים", "בודקין", "את", "אשתו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev drinks (betrothedOnly husbandClean : Bool) : Bool := !betrothedOnly && husbandClean

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 1).take 2 = ["רב", "עמרם"]) else
  if p = «rav-sheshet» then decide ((words.drop 7).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 45).take 8 = ["ארוסה", "ושומרת", "יבם", "לא", "שותות", "ולא", "נוטלות", "כתובה"]) ∧
    (drinks true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 74).take 8 = ["בזמן", "שהאיש", "מנוקה", "מעון", "המים", "בודקין", "את", "אשתו"]) ∧
    (drinks false false = false ∧ drinks false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterTestsOnlyACleanHusband
