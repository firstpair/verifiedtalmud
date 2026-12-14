import VerifiedTalmud.Catalog
/-! 27a:14–15. The flags mark selling to study Torah and selling to marry. Only these permit the sale. Study leads to action, and marriage fulfils “He formed it to be inhabited”; so the baraita does not prove that one Torah object may be exchanged for another. Rabbi Meir is written ר״מ. -/
namespace Talmud.SellingATorahScrollToMarry
open Catalog

def paragraph14 : List String := ["ת\"ש", "דא\"ר", "יוחנן", "משום", "ר\"מ", "אין", "מוכרין", "ס\"ת", "אלא", "ללמוד", "תורה", "ולישא", "אשה"]
def paragraph15 : List String := ["ש\"מ", "תורה", "בתורה", "שפיר", "דמי", "דלמא", "שאני", "תלמוד", "שהלמוד", "מביא", "לידי", "מעשה", "אשה", "נמי", "(ישעיהו", "מה,", "יח)", "לא", "תהו", "בראה", "לשבת", "יצרה", "אבל", "תורה", "בתורה", "לא"]

def words : List String := paragraph14 ++ paragraph15
abbrev maySell (forStudy forMarriage : Bool) := forStudy || forMarriage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["יוחנן", "משום"]) else
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 5 = ["אלא", "ללמוד", "תורה", "ולישא", "אשה"]) ∧
    (maySell true m = true ∧ maySell false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 5 = ["לא", "תהו", "בראה", "לשבת", "יצרה"]) ∧
    (maySell false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellingATorahScrollToMarry
