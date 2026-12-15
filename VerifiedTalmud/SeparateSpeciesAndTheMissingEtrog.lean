import VerifiedTalmud.Catalog
/-! 31b:3–4. Hold the required species complete. Yehuda’s binding requirement motivates the rejected exception for an additional detached species. A substitute leaves the required set incomplete even under the proposed exception. The passage also rejects bringing it as a reminder. -/
namespace Talmud.SeparateSpeciesAndTheMissingEtrog
open Catalog

def paragraph3 : List String := ["אמר", "מר", "כשם", "שאין", "פוחתין", "מהן", "כך", "אין", "מוסיפין", "עליהן", "פשיטא", "מהו", "דתימא", "הואיל", "ואמר", "רבי", "יהודה", "לולב", "צריך", "אגד", "ואי", "מייתי", "מינא", "אחרינא", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי", "קמ\"ל"]
def paragraph4 : List String := ["אמר", "מר", "לא", "מצא", "אתרוג", "לא", "יביא", "לא", "רמון", "ולא", "פריש", "ולא", "דבר", "אחר", "פשיטא", "מהו", "דתימא", "לייתי", "כי", "היכי", "שלא", "תשכח", "תורת", "אתרוג", "קמ\"ל", "זימנין", "דנפיק", "חורבא", "מיניה", "דאתי", "למסרך"]

def words : List String := paragraph3 ++ paragraph4
abbrev bindingTeacher := «rabbi-yehudah-b-ilai»
abbrev acceptable (complete extra separate ignoreSeparate : Bool) := complete && !(extra && !(separate && ignoreSeparate))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (e s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 5 = ["רבי", "יהודה", "לולב", "צריך", "אגד"] ∧
     (words.drop 24).take 7 = ["האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי", "קמ\"ל"]) ∧
    (bindingTeacher = «rabbi-yehudah-b-ilai» ∧ (acceptable true e s true ≠ acceptable true e s false ↔ e = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 12 = ["לא", "מצא", "אתרוג", "לא", "יביא", "לא", "רמון", "ולא", "פריש", "ולא", "דבר", "אחר"]) ∧
    (acceptable false true s i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.SeparateSpeciesAndTheMissingEtrog
