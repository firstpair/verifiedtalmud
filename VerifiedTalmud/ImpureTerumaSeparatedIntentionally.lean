import VerifiedTalmud.Catalog
/-! 25b:3. The first flag chooses Rabbi Yosei’s view, the second that it was done intentionally. For Rabbi Yosei it is teruma either way; Rav Yosef bases the contradiction between the baraitot on this dispute. Unwittingly it is teruma; intentionally it is not. -/
namespace Talmud.ImpureTerumaSeparatedIntentionally
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "הא", "ר'", "יוסי", "הא", "רבנן", "דתניא", "אין", "תורמין", "מן", "הטמא", "על", "הטהור", "ואם", "תרם", "בשוגג", "תרומתו", "תרומה", "במזיד", "אין", "תרומתו", "תרומה", "ר'", "יוסי", "אומר", "בין", "בשוגג", "בין", "במזיד", "תרומתו", "תרומה"]

abbrev terumaValid (yoseView intentional : Bool) := yoseView || !intentional

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "לא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 3 = ["יוסי", "אומר", "בין"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 6 = ["בין", "בשוגג", "בין", "במזיד", "תרומתו", "תרומה"]) ∧
    (terumaValid true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 4 = ["במזיד", "אין", "תרומתו", "תרומה"]) ∧
    (terumaValid false true = false ∧ terumaValid false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureTerumaSeparatedIntentionally
