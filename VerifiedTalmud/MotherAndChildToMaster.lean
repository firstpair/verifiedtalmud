import VerifiedTalmud.Catalog
/-! 25b:3–4. The flag records whether the mother remains with the master. On his view the child follows her. The verse is read as a condition. The child belongs to the master when the mother does. -/
namespace Talmud.MotherAndChildToMaster
open Catalog

def paragraph3 : List String := ["לימא", "אם", "שיירו", "משוייר", "תנאי", "היא", "דתניא", "האומר", "לשפחתו", "הרי", "את", "בת", "חורין", "וולדך", "עבד", "ולדה", "כמוה", "דברי", "ר'", "יוסי", "הגלילי", "וחכמים", "אומרים", "דבריו", "קיימין", "משום", "שנאמר", "(שמות", "כא,", "ד)", "האשה", "וילדיה", "תהיה", "לאדוניה"]
def paragraph4 : List String := ["קרא", "מאי", "תלמודא", "לרבנן", "אמר", "רבא", "(אמר)", "קרא", "לרבי", "יוסי", "הגלילי", "דקתני", "ולדה", "כמוה", "שנאמר", "האשה", "וילדיה", "תהיה", "לאדוניה", "בזמן", "שהאשה", "לאדוניה", "ולדה", "לאדוניה"]

def words : List String := paragraph3 ++ paragraph4
abbrev childToMaster (motherToMaster : Bool) := motherToMaster

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 19).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["ולדה", "כמוה", "דברי"]) ∧
    (childToMaster m = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 53).take 5 = ["בזמן", "שהאשה", "לאדוניה", "ולדה", "לאדוניה"]) ∧
    (childToMaster m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MotherAndChildToMaster
