import VerifiedTalmud.Catalog
/-! 19b:10. For Rabbi Yosei David married Michal only after Merab’s death, so the verse must be read out of sequence. The first flag is Rabbi Yosei’s view; the second a verse whose parts are mixed. Rabbi Yosei is the tanna Rabbi Yose ben Ḥalafta. He interpreted verses whose parts are mixed out of order. -/
namespace Talmud.RabbiYoseMixedVerses
open Catalog

def words : List String := ["ור'", "יוסי", "האי", "תנה", "את", "אשתי", "את", "מיכל", "מאי", "דריש", "ביה", "ר'", "יוסי", "לטעמיה", "דתניא", "רבי", "יוסי", "היה", "דורש", "מקראות", "מעורבין"]

abbrev inOrder (yoseView mixedVerses : Bool) := !(yoseView && mixedVerses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ור'", "יוסי"]) else
  if p = «mikhal» then decide ((words.drop 6).take 2 = ["את", "מיכל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «mikhal» = true ∧
     (words.drop 0).take 11 = ["ור'", "יוסי", "האי", "תנה", "את", "אשתי", "את", "מיכל", "מאי", "דריש", "ביה"]) ∧
    (inOrder false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «mikhal» = true ∧
     (words.drop 15).take 6 = ["רבי", "יוסי", "היה", "דורש", "מקראות", "מעורבין"]) ∧
    (inOrder true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbiYoseMixedVerses
