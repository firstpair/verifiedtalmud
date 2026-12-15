import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 112a:12–14. If the craftsman acquired the garment through its enhancement, the owner would not transgress by delaying; the baraita says he does. The flag marks the craftsman’s ownership. Rav Mari son of Rav Kahana says the case is laundering a thick garment, with no enhancement; anyone the model marks as rebutting is he. -/
namespace Talmud.CraftsmanEnhancementAndDelayedWages
open Catalog

def paragraph12 : List String := ["נימא", "מסייעא", "ליה", "הנותן", "טליתו", "לאומן", "גמרה", "והודיעו", "אפי'", "מכאן", "ועד", "עשרה", "ימים", "אינו", "עובר", "משום", "בל", "תלין", "נתנה", "לו", "בחצי", "היום", "מששקעה", "עליו", "חמה", "עובר", "משום", "בל", "תלין"]
def paragraph13 : List String := ["ואי", "אמרת", "אומן", "קונה", "בשבח", "כלי", "אמאי", "עובר"]
def paragraph14 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "בגרדא", "דסרבלא", "למאי", "יהבה", "ניהליה", "לרכוכי", "היינו", "שבחיה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev transgresses (craftsmanOwns : Bool) : Bool := !craftsmanOwns
abbrev rebuts (p : Person) : Bool := decide (p = «rav-mari-b-rav-kahana»)

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 37).take 6 = ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 29).take 8 = ["ואי", "אמרת", "אומן", "קונה", "בשבח", "כלי", "אמאי", "עובר"]) ∧
    (transgresses true = false ∧ transgresses false = true ∧ transgresses c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 43).take 2 = ["בגרדא", "דסרבלא"]) ∧
    (∀ p : Person, rebuts p = true → p = «rav-mari-b-rav-kahana») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.CraftsmanEnhancementAndDelayedWages
