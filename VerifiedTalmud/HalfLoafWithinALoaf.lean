import VerifiedTalmud.Catalog
/-! 80b:6–7. Two half loaves make the loaf whose eating time sets the span. A true flag means the verse is only a support. -/
namespace Talmud.HalfLoafWithinALoaf
open Catalog

def paragraph6 : List String := ["מתקיף", "לה", "רבא", "(בכותבת)", "בכדי", "אכילת", "פרס", "חצי", "פרס", "בכדי", "אכילת", "פרס", "א\"ל", "רב", "פפא", "הנח", "לטומאת", "גוויה", "דלאו", "דאורייתא", "היא"]
def paragraph7 : List String := ["ומי", "אמר", "רב", "פפא", "הכי", "והכתיב", "(ויקרא", "יא,", "מג)", "ולא", "תטמאו", "בהם", "ונטמתם", "בם", "וא\"ר", "פפא", "מכאן", "שטומאת", "גוויה", "דאורייתא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

def words : List String := paragraph6 ++ paragraph7
abbrev biblical (verseIsSupport : Bool) := !verseIsSupport

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["מתקיף", "לה", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 13).take 3 = ["רב", "פפא", "הנח"]) else
  false

theorem textualCase (h p : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 5 = ["חצי", "פרס", "בכדי", "אכילת", "פרס"]) ∧
    (h + h = p → h ≤ p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 41).take 4 = ["מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (biblical s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HalfLoafWithinALoaf
