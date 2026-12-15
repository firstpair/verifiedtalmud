import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83b:17. The narrative names the householder Bala. The book supplying their association is a distinct catalog entry. Compare the written forms with the prefixed letter. The resemblance explains the reported wordplay without inferring anyone’s character. -/
namespace Talmud.BalaAndTheWordInEzekiel
open Catalog

def words : List String := ["ולבסוף", "הוו", "דייקי", "בשמא", "כי", "מטו", "לההוא", "ביתא", "דשמיה", "בלה", "לא", "עיילו", "לגביה", "אמרי", "שמע", "מינה", "רשע", "הוא", "דכתיב", "(יחזקאל", "כג,", "מג)", "ואמר", "לבלה", "נאופים", "(כמו", "אחרי", "בלותי", "היתה", "לי", "עדנה", "(בראשית", "יח,", "יב)", "כלומר", "זקנה", "בנאופים)"]

abbrev host := «bala-of-yoma»
abbrev citation := «ezekiel»
abbrev citedForm := "ל" ++ "בלה"

def inPassage (p : Person) : Bool :=
  if p = «bala-of-yoma» then decide ((words.drop 9).take 1 = ["בלה"]) else
  if p = «ezekiel» then decide ((words.drop 19).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «bala-of-yoma» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 8).take 5 = ["דשמיה", "בלה", "לא", "עיילו", "לגביה"]) ∧
    (host ≠ citation ∧ host = «bala-of-yoma») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bala-of-yoma» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 18).take 7 = ["דכתיב", "(יחזקאל", "כג,", "מג)", "ואמר", "לבלה", "נאופים"]) ∧
    (citedForm = "לבלה" ∧ citedForm ≠ "בלה" ∧ citation = «ezekiel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BalaAndTheWordInEzekiel
