import VerifiedTalmud.Catalog
/-! 77a:8. A true flag denotes Rabbi Yose’s view and a false flag Rabbi Yehuda’s, as the objection to Ulla sets them out. Rabbi Yehuda equates the daughter of a male convert with the daughter of a disqualified priest. -/
namespace Talmud.AmmoniteConvertDaughter
open Catalog

def words : List String := ["אמר", "עולא", "א\"ר", "יוחנן", "בת", "גר", "עמוני", "כשרה", "לכהונה", "א\"ל", "רבא", "בר", "עולא", "לעולא", "כמאן", "אי", "כר'", "יהודה", "הא", "אמר", "בת", "גר", "זכר", "כבת", "חלל", "זכר", "ואי", "כרבי", "יוסי", "פשיטא", "הא", "אמר", "אף", "גר", "שנשא", "גיורת", "בתו", "כשרה", "לכהונה"]

abbrev fit (yoseView : Bool) := yoseView

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 28).take 1 = ["יוסי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 5 = ["בת", "גר", "עמוני", "כשרה", "לכהונה"] ∧
     (words.drop 26).take 4 = ["ואי", "כרבי", "יוסי", "פשיטא"]) ∧
    (fit v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 6 = ["בת", "גר", "זכר", "כבת", "חלל", "זכר"]) ∧
    (fit a ≠ fit b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AmmoniteConvertDaughter
