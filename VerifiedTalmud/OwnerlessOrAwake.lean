import VerifiedTalmud.Catalog
/-! 45b:4–6. That ownerless objects acquire residence, so a sleeper does too; the flags mark that rule and the “since he would acquire awake” reasoning. Ownerless objects do not acquire, but a person does: since he would acquire awake, he acquires asleep. Without either reason he would not. -/
namespace Talmud.OwnerlessOrAwake
open Catalog

def paragraph4 : List String := ["גמ׳", "בעי", "רבא", "מאי", "קסבר", "ר'", "יוחנן", "בן", "נורי", "מסבר", "קא", "סבר", "חפצי", "הפקר", "קונין", "שביתה"]
def paragraph5 : List String := ["ובדין", "הוא", "דליפלוג", "בכלים", "והא", "דקמיפלגי", "באדם", "להודיעך", "כוחן", "דרבנן", "דאע\"ג", "דאיכא", "למימר", "הואיל", "וניעור", "קנה", "ישן", "נמי", "קנה", "קמ\"ל", "דלא"]
def paragraph6 : List String := ["או", "דילמא", "קסבר", "ר'", "יוחנן", "בן", "נורי", "בעלמא", "חפצי", "הפקר", "אין", "קונין", "שביתה", "והכא", "היינו", "טעמא", "הואיל", "וניעור", "קנה", "ישן", "נמי", "קנה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev personAcquires (ownerlessAcquire sinceAwake : Bool) : Bool := ownerlessAcquire || sinceAwake

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["בעי", "רבא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 5).take 4 = ["ר'", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 12).take 4 = ["חפצי", "הפקר", "קונין", "שביתה"]) ∧
    (personAcquires true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 29).take 6 = ["הואיל", "וניעור", "קנה", "ישן", "נמי", "קנה"]) ∧
    (personAcquires false true = true ∧ personAcquires false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OwnerlessOrAwake
