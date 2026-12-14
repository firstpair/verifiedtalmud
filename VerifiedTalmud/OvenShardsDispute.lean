import VerifiedTalmud.Catalog
/-! 125a:4–6. The first flag marks the lenient view, which is Rabbi Meir’s. His name is abbreviated in the text and he is not linked. The other flags record some use and a use like the original one. The rule is stated only in terms of use, so it would apply to the shards of any vessel. That is Rava’s objection. -/
namespace Talmud.OvenShardsDispute
open Catalog

def paragraph4 : List String := ["ת\"ר", "שברי", "תנור", "ישן", "הרי", "הן", "ככל", "הכלים", "הניטלין", "בחצר", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "אין", "ניטלין", "העיד", "ר'", "יוסי", "משום", "ר\"א", "בן", "יעקב", "על", "שברי", "תנור", "ישן", "שניטלין", "בשבת", "ועל", "כיסויו", "שאינו", "צריך", "בית", "יד"]
def paragraph5 : List String := ["במאי", "קמיפלגי", "אמר", "אביי", "בעושין", "מעין", "מלאכה", "ואין", "עושין", "מעין", "מלאכתן", "קמיפלגי", "ואזדא", "ר'", "יהודה", "לטעמיה", "ור\"מ", "לטעמיה"]
def paragraph6 : List String := ["מתקיף", "לה", "רבא", "אי", "הכי", "אדמיפלגי", "בשברי", "תנור", "ליפלגו", "בשברי", "כלים", "בעלמא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev movable (lenientView someUse originalUse : Bool) := originalUse || (lenientView && someUse)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 4 = ["יהודה", "אומר", "אין", "ניטלין"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 2 = ["יוסי", "משום"]) else
  if p = «abaye» then decide ((words.drop 39).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 56).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 7 = ["בעושין", "מעין", "מלאכה", "ואין", "עושין", "מעין", "מלאכתן"]) ∧
    (movable v true false = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 62).take 4 = ["ליפלגו", "בשברי", "כלים", "בעלמא"]) ∧
    (movable false w false = false ∧ movable v w true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;> decide

end Talmud.OvenShardsDispute
