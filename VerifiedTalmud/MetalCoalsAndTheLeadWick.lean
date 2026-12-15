import VerifiedTalmud.Catalog
/-! 75a:12–13. The flags mark a burning that comes from fire and a verse worded “in fire she shall be burned”. Rav Mattana says a wick of molten lead was used, which challenges the claim that hot metal is not fire. “She shall be burned” includes every burning that comes from fire; without that wording, metal coals would not count. -/
namespace Talmud.MetalCoalsAndTheLeadWick
open Catalog

def paragraph12 : List String := ["וגחלים", "של", "מתכת", "לאו", "אש", "הוא", "והא", "גבי", "בת", "כהן", "דכתיב", "(ויקרא", "כא,", "ט)", "באש", "תשרף", "ואמר", "רב", "מתנה", "פתילה", "של", "אבר", "היו", "עושין", "לה"]
def paragraph13 : List String := ["שאני", "התם", "דאמר", "קרא", "באש", "תשרף", "תשרף", "לרבות", "כל", "שריפות", "הבאות", "מן", "האש"]

def words : List String := paragraph12 ++ paragraph13
abbrev countsAsBurning (fromFire inFireWording : Bool) : Bool := fromFire && inFireWording

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 18).take 1 = ["מתנה"]) else
  false

theorem textualCase  :
    (inPassage «rav-matenah» = true ∧
     (words.drop 19).take 6 = ["פתילה", "של", "אבר", "היו", "עושין", "לה"]) ∧
    (countsAsBurning true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 31).take 7 = ["תשרף", "לרבות", "כל", "שריפות", "הבאות", "מן", "האש"]) ∧
    (countsAsBurning true false = false ∧ countsAsBurning false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MetalCoalsAndTheLeadWick
