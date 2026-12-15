import VerifiedTalmud.Catalog
/-! 23a:5–6. Compare the proposed inclusive reading with the restrictive one, holding the other circumstances fixed. The explicit exclusion of others distinguishes the two interpretations of receiving the document. -/
namespace Talmud.MeirAndTheInclusiveReadingOfPersonalReceipt
open Catalog

def paragraph5 : List String := ["אי", "הכי", "אימא", "סיפא", "בשטר", "על", "ידי", "עצמו", "על", "ידי", "עצמו", "אין", "על", "ידי", "אחרים", "לא", "ואי", "מדעתו", "על", "ידי", "אחרים", "אמאי", "לא"]
def paragraph6 : List String := ["וכי", "תימא", "מאי", "ע\"י", "עצמו", "אף", "ע\"י", "עצמו", "והא", "קמ\"ל", "דגיטו", "וידו", "באים", "כאחד", "והא", "לא", "תני", "הכי", "דתניא", "בשטר", "ע\"י", "עצמו", "ולא", "ע\"י", "אחרים", "דברי", "ר\"מ"]

def words : List String := paragraph5 ++ paragraph6
abbrev authority := «rabbi-meir»
abbrev accepts (inclusive personal : Bool) := personal || inclusive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 49).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 6 = ["מאי", "ע\"י", "עצמו", "אף", "ע\"י", "עצמו"] ∧
     (words.drop 33).take 4 = ["דגיטו", "וידו", "באים", "כאחד"]) ∧
    (accepts i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 42).take 8 = ["בשטר", "ע\"י", "עצמו", "ולא", "ע\"י", "אחרים", "דברי", "ר\"מ"]) ∧
    (authority = «rabbi-meir» ∧ (accepts true p ≠ accepts false p ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MeirAndTheInclusiveReadingOfPersonalReceipt
