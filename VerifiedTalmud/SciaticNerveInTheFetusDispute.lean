import VerifiedTalmud.Catalog
/-! 89b:9–10. The Gemara sets it in the offspring of consecrated animals: the tanna holds the nerve prohibition applies to a fetus and that offspring are sanctified in the womb, so both come together. The flags mark these two premises. The mishna means that this matter is a dispute between Rabbi Yehuda and the Rabbis: for Rabbi Yehuda the nerve of a fetus is not forbidden. The flags mark Rabbi Yehuda’s view and a fetus. -/
namespace Talmud.SciaticNerveInTheFetusDispute
open Catalog

def paragraph9 : List String := ["אלא", "הכא", "בולדות", "קדשים", "עסקינן", "וקסבר", "נוהג", "בשליל", "וקסבר", "ולדות", "קדשים", "במעי", "אמן", "הן", "קדושים", "דאיסור", "גיד", "ואיסור", "מוקדשין", "בהדי", "הדדי", "קאתי"]
def paragraph10 : List String := ["ומי", "מצית", "מוקמת", "לה", "בשליל", "והא", "מדקתני", "סיפא", "נוהג", "בשליל", "מכלל", "דרישא", "לאו", "בשליל", "עסקינן", "הכי", "קאמר", "דבר", "זה", "מחלוקת", "דרבי", "יהודה", "ורבנן"]

def words : List String := paragraph9 ++ paragraph10
abbrev bothProhibitionsTogether (appliesToFetus sanctifiedInWomb : Bool) : Bool := appliesToFetus && sanctifiedInWomb
abbrev forbiddenInFetus (yehuda isFetus : Bool) : Bool := !(yehuda && isFetus)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["וקסבר", "נוהג", "בשליל"]) ∧
    (bothProhibitionsTogether true true = true ∧ bothProhibitionsTogether false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 6 = ["דבר", "זה", "מחלוקת", "דרבי", "יהודה", "ורבנן"]) ∧
    (forbiddenInFetus true true = false ∧ forbiddenInFetus false true = true ∧ forbiddenInFetus y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SciaticNerveInTheFetusDispute
