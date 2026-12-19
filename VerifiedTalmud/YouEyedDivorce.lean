import VerifiedTalmud.Catalog
/-! 50a:1–2. In her ketuba. You eyed divorce. -/
namespace Talmud.YouEyedDivorce
open Catalog

def paragraph1 : List String := ["ואחת", "שיחד", "לה", "בכתובתה", "ואחת", "שהכניסה", "לו", "שום", "משלה"]
def paragraph2 : List String := ["למעוטי", "מאי", "אילימא", "למעוטי", "שאר", "נכסים", "כל", "שכן", "דהויא", "ליה", "איבה", "דאמר", "לה", "עיניך", "נתת", "בגירושין", "ובמיתה"]

def words : List String := paragraph1 ++ paragraph2
abbrev enmity4355 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואחת", "שיחד", "לה", "בכתובתה"]) ∧
    (enmity4355 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["עיניך", "נתת", "בגירושין", "ובמיתה"]) ∧
    (enmity4355 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YouEyedDivorce
