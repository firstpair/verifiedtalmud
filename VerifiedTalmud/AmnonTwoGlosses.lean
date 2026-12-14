import VerifiedTalmud.Catalog
/-! 21a:21–22. Record the chain of transmission stated in the paragraph. The first flag is the reading that a hair became entangled by itself and the second that she tied it. The Gemara replaces the first with the second. -/
namespace Talmud.AmnonTwoGlosses
open Catalog

def paragraph21 : List String := ["(שמואל", "ב", "יג,", "ד)", "ויאמר", "מדוע", "אתה", "ככה", "דל", "בן", "המלך", "ויאמר", "לו", "יונדב", "שכב", "על", "משכבך", "והתחל", "וגו'", "עד", "ועשתה", "לעיני", "את", "הבריה", "(שמואל", "ב", "יג,", "ט)", "ותקח", "המשרת", "ותצוק", "לפניו", "אמר", "רב", "יהודה", "אמר", "רב", "שעשתה", "לו", "מיני", "טיגון"]
def paragraph22 : List String := ["(שמואל", "ב", "יג,", "טו)", "וישנאה", "אמנון", "שנאה", "גדולה", "מאוד", "מ\"ט", "אמר", "ר'", "יצחק", "נימא", "נקשרה", "לו", "ועשאתו", "כרות", "שפכה", "וכי", "נקשרה", "לו", "איהי", "מאי", "עבדה", "אלא", "אימא", "קשרה", "לו", "נימא", "ועשאתו", "כרות", "שפכה"]

def words : List String := paragraph21 ++ paragraph22
abbrev reporter (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rav» else none
abbrev accepted (itTangled sheTied : Bool) := !itTangled && sheTied

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 32).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 35).take 3 = ["אמר", "רב", "שעשתה"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 53).take 1 = ["יצחק"]) else
  if p = «amnon» then decide ((words.drop 46).take 1 = ["אמנון"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «amnon» = true ∧
     (words.drop 37).take 4 = ["שעשתה", "לו", "מיני", "טיגון"]) ∧
    (reporter «rav-yehudah-b-yechezkel» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «amnon» = true ∧
     (words.drop 68).take 6 = ["קשרה", "לו", "נימא", "ועשאתו", "כרות", "שפכה"]) ∧
    (accepted a b = true ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AmnonTwoGlosses
