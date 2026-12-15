import VerifiedTalmud.Catalog
/-! 28a:4. The first flag says the bill was found in a closed container, the second that much time has passed. Rabba bar bar Ḥana says a ḥafisa is a small leather bag; found in one, the bill is valid even after a long time. It is an old man’s satchel, likewise a container, where a bill found is valid. -/
namespace Talmud.BillOfDivorceFoundInASatchel
open Catalog

def words : List String := ["מצאו", "בחפיסה", "או", "בדלוסקמא:", "מאי", "חפיסה", "אמר", "רבה", "בר", "בר", "חנה", "חמת", "קטנה", "מאי", "דלוסקמא", "טליקא", "דסבי:"]

abbrev validFound (inContainer longAgo : Bool) : Bool := inContainer || !longAgo

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 7).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 4).take 9 = ["מאי", "חפיסה", "אמר", "רבה", "בר", "בר", "חנה", "חמת", "קטנה"]) ∧
    (validFound true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 13).take 4 = ["מאי", "דלוסקמא", "טליקא", "דסבי:"]) ∧
    (validFound c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BillOfDivorceFoundInASatchel
