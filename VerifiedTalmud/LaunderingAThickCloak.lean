import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 99a:5–7. The first flag says the craftsman returned the garment, the second that the sun set on it. Only both together make the owner transgress. The first flag says a craftsman acquires through enhancement, the second that the garment was enhanced. For a thick cloak there is no enhancement, so the wage is owed either way. -/
namespace Talmud.LaunderingAThickCloak
open Catalog

def paragraph5 : List String := ["תא", "שמע", "הנותן", "טליתו", "לאומן", "גמרו", "והודיעו", "אפילו", "מכאן", "ועד", "עשרה", "ימים", "אינו", "עובר", "עליו", "משום", "(ויקרא", "יט,", "יג)", "לא", "תלין", "נתנה", "לו", "בחצי", "היום", "כיון", "ששקעה", "עליו", "החמה", "עובר", "עליו", "משום", "בל", "תלין"]
def paragraph6 : List String := ["ואי", "ס\"ד", "אומן", "קונה", "בשבח", "כלי", "אמאי", "עובר", "משום", "בל", "תלין"]
def paragraph7 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "בגרדא", "דסרבלא", "דליכא", "שבחא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev violatesDelay (handedOver sunset : Bool) : Bool := handedOver && sunset
abbrev ownerOwesWage (craftsmanAcquires enhanced : Bool) : Bool := !(craftsmanAcquires && enhanced)

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 46).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 25).take 9 = ["כיון", "ששקעה", "עליו", "החמה", "עובר", "עליו", "משום", "בל", "תלין"]) ∧
    (violatesDelay true true = true ∧ violatesDelay h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 51).take 4 = ["בגרדא", "דסרבלא", "דליכא", "שבחא"]) ∧
    (ownerOwesWage a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LaunderingAThickCloak
