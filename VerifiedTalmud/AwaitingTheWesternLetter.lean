import VerifiedTalmud.Catalog
/-! 41b:4. Model the reply as retaining the current ruling until the promised contrary authority is produced. Assume the delivered letter has the promised content and is accepted as authoritative. -/
namespace Talmud.AwaitingTheWesternLetter
open Catalog

def words : List String := ["א\"ל", "והא", "מייתינא", "לך", "איגרתא", "ממערבא", "דאין", "הלכה", "כר'", "שמעון", "בן", "אלעזר", "א\"ל", "לכי", "תיתי"]

abbrev retain (_promised delivered : Bool) := !delivered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 8).take 4 = ["כר'", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 1).take 5 = ["והא", "מייתינא", "לך", "איגרתא", "ממערבא"] ∧
     (words.drop 6).take 6 = ["דאין", "הלכה", "כר'", "שמעון", "בן", "אלעזר"]) ∧
    (retain true d = retain false d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 12).take 3 = ["א\"ל", "לכי", "תיתי"]) ∧
    (retain true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AwaitingTheWesternLetter
