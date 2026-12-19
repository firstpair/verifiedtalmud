import VerifiedTalmud.Catalog
/-! 22a:10. Model the objection to Rav Ashi by initially singling out only altar water as a libation. That leaves water used for idolatry alongside ordinary poured water. Apply the cited term for libations to idolatrous rites too. For the benefit argument the water compared with blood is now precisely ordinary water. -/
namespace Talmud.OrdinaryWaterAndTwoLibations
open Catalog

def words : List String := ["ואימא", "כמים", "הנשפכין", "לפני", "ע\"ז", "התם", "נמי", "ניסוך", "איקרי", "דכתיב", "(דברים", "לב,", "לח)", "ישתו", "יין", "נסיכם"]

def context22ap9 : List String := ["ואימא", "כמים", "המתנסכים", "על", "גבי", "המזבח", "אמר", "רבי", "אבהו", "כמים", "רוב", "מים", "מידי", "רוב", "מים", "כתיב", "אלא", "אמר", "רב", "אשי", "כמים", "הנשפכין", "ולא", "כמים", "הניסכין"]
def context22ap8 : List String := ["שאני", "דם", "דאיתקש", "למים", "דכתיב", "(דברים", "יב,", "כד)", "לא", "תאכלנו", "על", "הארץ", "תשפכנו", "כמים", "מה", "מים", "מותרין", "אף", "דם", "מותר"]
inductive Water where
  | ordinary | altar | idol
  deriving DecidableEq
def poured : Water → Bool
  | .altar => false
  | _ => true
def libation (x : Water) := x != .ordinary
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context22ap9.drop 17).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (w : Water) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["ואימא", "כמים", "הנשפכין", "לפני", "ע\"ז"]) ∧
    (((context22ap8.drop 10).take 10 = ["על", "הארץ", "תשפכנו", "כמים", "מה", "מים", "מותרין", "אף", "דם", "מותר"] ∧ (context22ap9.drop 20).take 5 = ["כמים", "הנשפכין", "ולא", "כמים", "הניסכין"]) ∧ ((poured w = true ∧ w ≠ .ordinary) ↔ w = .idol)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Water) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 4 = ["התם", "נמי", "ניסוך", "איקרי"] ∧
     (words.drop 13).take 3 = ["ישתו", "יין", "נסיכם"]) ∧
    (((context22ap8.drop 10).take 10 = ["על", "הארץ", "תשפכנו", "כמים", "מה", "מים", "מותרין", "אף", "דם", "מותר"] ∧ (context22ap9.drop 20).take 5 = ["כמים", "הנשפכין", "ולא", "כמים", "הניסכין"]) ∧ ((poured w = true ∧ libation w = false) ↔ w = .ordinary)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OrdinaryWaterAndTwoLibations
