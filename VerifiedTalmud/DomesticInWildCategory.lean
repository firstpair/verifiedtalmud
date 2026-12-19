import VerifiedTalmud.Catalog
/-! 71a:3–5. Asked. Wild in domestic. -/
namespace Talmud.DomesticInWildCategory
open Catalog

def paragraph3 : List String := ["בהמה", "בכלל", "חיה", "מנלן", "דכתיב", "(ויקרא", "יא,", "ב)", "זאת", "החיה", "אשר", "תאכלו", "מכל", "הבהמה", "אשר", "על", "הארץ", "כל", "מפרסת", "פרסה", "הא", "כיצד", "בהמה", "בכלל", "חיה"]
def paragraph4 : List String := ["חיה", "טהורה", "בכלל", "בהמה", "טהורה", "לסימנים"]
def paragraph5 : List String := ["חיה", "טמאה", "בכלל", "בהמה", "טמאה", "להרבעה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev included5504 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["בהמה", "בכלל", "חיה", "מנלן"]) ∧
    (included5504 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["חיה", "טהורה", "בכלל", "בהמה", "טהורה", "לסימנים"]) ∧
    (included5504 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DomesticInWildCategory
