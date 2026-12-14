import VerifiedTalmud.Catalog
/-! 15a:9–11. If she went before Passover she is forbidden to benefit from him until Passover. The first flag says she went before Passover, the second that it is still before Passover. If she went before Passover she is forbidden and is flogged for benefit; if she did not go she is merely forbidden, without lashes. The first flag says she went, the second that she benefited. -/
namespace Talmud.PesachVowWentBeforeRabbiAbba
open Catalog

def paragraph9 : List String := ["תנן", "שאת", "נהנית", "לי", "עד", "הפסח", "אם", "תלכי", "לבית", "אביך", "עד", "החג", "הלכה", "לפני", "הפסח", "אסורה", "בהנאתו", "עד", "הפסח"]
def paragraph10 : List String := ["הלכה", "לפני", "הפסח", "אסורה", "לא", "הלכה", "לא"]
def paragraph11 : List String := ["אמר", "רבי", "אבא", "הלכה", "לפני", "הפסח", "אסורה", "ולוקה", "לא", "הלכה", "אסורה", "בעלמא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev forbiddenNow (wentBefore beforePesach : Bool) : Bool := beforePesach
abbrev lashes (wentBefore benefited : Bool) : Bool := wentBefore && benefited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 26).take 4 = ["אמר", "רבי", "אבא", "הלכה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 12).take 7 = ["הלכה", "לפני", "הפסח", "אסורה", "בהנאתו", "עד", "הפסח"]) ∧
    (forbiddenNow true true = true ∧ forbiddenNow w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 29).take 9 = ["הלכה", "לפני", "הפסח", "אסורה", "ולוקה", "לא", "הלכה", "אסורה", "בעלמא"]) ∧
    (lashes true true = true ∧ lashes false b = false ∧ forbiddenNow false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PesachVowWentBeforeRabbiAbba
