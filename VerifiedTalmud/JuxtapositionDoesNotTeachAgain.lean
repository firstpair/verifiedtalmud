import VerifiedTalmud.Catalog
/-! 49b:14–15. Juxtaposition (0), verbal analogy and a fortiori. A matter learned by juxtaposition does not teach by juxtaposition again; teaching by verbal analogy remains a question. -/
namespace Talmud.JuxtapositionDoesNotTeachAgain
open Catalog

def paragraph14 : List String := ["(היק\"ש", "וגזיר\"ה", "שו\"ה", "ק\"ל", "וחומ\"ר", "סימן):"]
def paragraph15 : List String := ["דבר", "הלמד", "בהיקש", "אין", "חוזר", "ומלמד", "מהיקש", "אי", "מדרבא", "אי", "מדרבינא", "דבר", "הלמד", "בהיקש", "מהו", "שילמד", "בגזירה", "שוה"]

def words : List String := paragraph14 ++ paragraph15
abbrev teaches2406 (learned teach : Nat) : Bool := !(learned == 0 && teach == 0)
abbrev methods2406 : List String := ["juxtaposition","verbal analogy","a fortiori"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 2 = ["אי", "מדרבא"]) else
  if p = «ravina-(i)» then decide ((words.drop 15).take 2 = ["אי", "מדרבינא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 6 = ["(היק\"ש", "וגזיר\"ה", "שו\"ה", "ק\"ל", "וחומ\"ר", "סימן):"]) ∧
    (methods2406.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 6).take 7 = ["דבר", "הלמד", "בהיקש", "אין", "חוזר", "ומלמד", "מהיקש"]) ∧
    (teaches2406 0 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JuxtapositionDoesNotTeachAgain
