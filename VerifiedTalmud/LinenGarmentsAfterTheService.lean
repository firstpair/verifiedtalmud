import VerifiedTalmud.Catalog
/-! 12b:10. Compare mandatory interment with Rabbi Dosa’s narrower prohibition. Limit alternatives to another Yom Kippur and ordinary priestly service. -/
namespace Talmud.LinenGarmentsAfterTheService
open Catalog

def words : List String := ["ואזדא", "ר'", "דוסא", "לטעמיה", "דתניא", "(ויקרא", "טז,", "כג)", "והניחם", "שם", "מלמד", "שטעונין", "גניזה", "רבי", "דוסא", "אומר", "שלא", "ישתמש", "בהן", "יוה\"כ", "אחר"]

abbrev reuse (dosa laterAtonement : Bool) := dosa && !laterAtonement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 13).take 2 = ["רבי", "דוסא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 8).take 5 = ["והניחם", "שם", "מלמד", "שטעונין", "גניזה"] ∧
     (words.drop 13).take 8 = ["רבי", "דוסא", "אומר", "שלא", "ישתמש", "בהן", "יוה\"כ", "אחר"]) ∧
    (reuse d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 13).take 8 = ["רבי", "דוסא", "אומר", "שלא", "ישתמש", "בהן", "יוה\"כ", "אחר"]) ∧
    (reuse true y ≠ reuse false y ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.LinenGarmentsAfterTheService
