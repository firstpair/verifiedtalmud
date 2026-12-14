import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26a:20–21. The flag is whether the inference starts from damages caused by the foot rather than from ransom. The inference starts from ransom for the foot, so it is not refutable and such ransom exists. -/
namespace Talmud.RansomForTheFoot
open Catalog

def paragraph20 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "ה\"נ", "מסתברא", "דאיכא", "כופר", "ברגל", "דאי", "ס\"ד", "ליכא", "כופר", "ברגל", "ותנא", "מניזקין", "דרגל", "מייתי", "לה", "לפרוך", "מה", "לניזקין", "דרגל", "שכן", "ישנן", "ברגל"]
def paragraph21 : List String := ["אלא", "לאו", "ש\"מ", "מכופר", "דרגל", "מייתי", "לה", "אלמא", "איכא", "כופר", "ברגל", "שמע", "מינה:"]

def words : List String := paragraph20 ++ paragraph21
abbrev refutable (derivedFromDamagesOfFoot : Bool) := derivedFromDamagesOfFoot
abbrev footRansom (derivedFromRansomOfFoot : Bool) := derivedFromRansomOfFoot

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 2).take 2 = ["אחא", "מדפתי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 20).take 7 = ["לפרוך", "מה", "לניזקין", "דרגל", "שכן", "ישנן", "ברגל"]) ∧
    (refutable d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 35).take 5 = ["איכא", "כופר", "ברגל", "שמע", "מינה:"]) ∧
    (refutable false = false ∧ footRansom true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RansomForTheFoot
