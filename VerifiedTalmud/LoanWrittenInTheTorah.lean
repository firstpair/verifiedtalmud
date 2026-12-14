import VerifiedTalmud.Catalog
/-! 6b:17. The first flag marks a loan in a document, the second a debt written in the Torah, the third Rabbi Yosei’s view. On every view an oral loan is not collected from heirs. Whether a debt written in the Torah is like one written in a document: Rabbi Yosei says it is, so it is collected from the heirs. Rabbi Yosei is the Tanna of the mishna. -/
namespace Talmud.LoanWrittenInTheTorah
open Catalog

def words : List String := ["רבא", "אמר", "דכ\"ע", "מלוה", "על", "פה", "אינו", "גובה", "מן", "היורשין", "והכא", "במלוה", "כתובה", "בתורה", "קמיפלגי", "תנא", "קמא", "סבר", "מלוה", "כתובה", "בתורה", "לאו", "ככתובה", "בשטר", "דמיא", "ורבי", "יוסי", "סבר", "ככתובה", "בשטר", "דמיא"]

abbrev fromHeirs (inDocument writtenInTorah byYosei : Bool) := inDocument || (writtenInTorah && byYosei)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 3 = ["ורבי", "יוסי", "סבר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 7 = ["מלוה", "על", "פה", "אינו", "גובה", "מן", "היורשין"]) ∧
    (fromHeirs false false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (t y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 6 = ["ורבי", "יוסי", "סבר", "ככתובה", "בשטר", "דמיא"]) ∧
    (fromHeirs false true y = y ∧ fromHeirs true t y = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases y <;> decide

end Talmud.LoanWrittenInTheTorah
