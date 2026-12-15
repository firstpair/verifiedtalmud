import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29b:1–3. A beit haperas that has been trodden into a path is pure. The first flag is a beit haperas; the second that it has been trodden. Abaye: like a laborer idle from that same labor he would otherwise do. The first flag is that he is paid as an idle laborer; the second that the idleness is from his own typical labor. -/
namespace Talmud.ElderlyExaminerRidesTheDonkey
open Catalog

def paragraph1 : List String := ["ורב", "יהודה", "בר", "אמי", "משמיה", "דרב", "יהודה", "אמר", "בית", "הפרס", "שנידש", "טהור"]
def paragraph2 : List String := ["א\"נ", "בשאר", "טומאות", "דלא", "מזהר", "עלייהו:"]
def paragraph3 : List String := ["אם", "היה", "זקן", "מרכיבו", "על", "החמור:", "תנא", "כפועל", "בטל", "אמר", "אביי", "כפועל", "בטל", "של", "אותה", "מלאכה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev pureAfterTrodden (beitHaperas trodden : Bool) : Bool := !beitHaperas || trodden
abbrev idlePay (idle sameLabor : Bool) : Bool := idle && sameLabor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ami» then decide ((words.drop 0).take 4 = ["ורב", "יהודה", "בר", "אמי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["דרב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 28).take 1 = ["אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ami» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 4 = ["בית", "הפרס", "שנידש", "טהור"]) ∧
    (pureAfterTrodden true true = true ∧ pureAfterTrodden true false = false ∧ pureAfterTrodden false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ami» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 6 = ["אמר", "אביי", "כפועל", "בטל", "של", "אותה"]) ∧
    (idlePay true true = true ∧ idlePay i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ElderlyExaminerRidesTheDonkey
