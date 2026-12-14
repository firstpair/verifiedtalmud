import VerifiedTalmud.Catalog
/-! 36b:5–7. A very old man, a eunuch and one without children; Rabbi Yehuda adds a cruel man. The flags mark old age and childlessness. A mamzer, who may not judge capital cases; the second flag marks fitness to judge at all. -/
namespace Talmud.MamzerAndConvertJudgeMoneyCases
open Catalog

def paragraph5 : List String := ["הא", "איכא", "אחריתי", "דתניא", "אין", "מושיבין", "בסנהדרין", "זקן", "וסריס", "ומי", "שאין", "לו", "בנים", "ר'", "יהודה", "מוסיף", "אף", "אכזרי", "וחילופיהן", "במסית", "דרחמנא", "אמר", "(דברים", "יג,", "ט)", "לא", "תחמול", "ולא", "תכסה", "עליו:"]
def paragraph6 : List String := ["הכל", "כשרין", "לדון", "דיני", "ממונות:", "הכל", "לאתויי", "מאי", "אמר", "רב", "יהודה", "לאתויי", "ממזר"]
def paragraph7 : List String := ["הא", "תנינא", "חדא", "זימנא", "כל", "הראוי", "לדון", "דיני", "נפשות", "ראוי", "לדון", "דיני", "ממונות", "ויש", "ראוי", "לדון", "דיני", "ממונות", "ואין", "ראוי", "לדון", "דיני", "נפשות", "והוינן", "בה", "לאתויי", "מאי", "ואמר", "רב", "יהודה", "לאתויי", "ממזר", "חדא", "לאתויי", "גר", "וחדא", "לאתויי", "ממזר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayJudgeMoney (fitForCapital fitAtAll : Bool) := fitForCapital || fitAtAll
abbrev seatedOnSanhedrin (old childless : Bool) := !old && !childless

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 3 = ["יהודה", "מוסיף", "אף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 37).take 4 = ["מאי", "אמר", "רב", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 9 = ["אין", "מושיבין", "בסנהדרין", "זקן", "וסריס", "ומי", "שאין", "לו", "בנים"]) ∧
    (seatedOnSanhedrin o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 35).take 8 = ["הכל", "לאתויי", "מאי", "אמר", "רב", "יהודה", "לאתויי", "ממזר"]) ∧
    (mayJudgeMoney false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MamzerAndConvertJudgeMoneyCases
