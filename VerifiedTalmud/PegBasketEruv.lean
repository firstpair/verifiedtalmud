import VerifiedTalmud.Catalog
/-! 155a:1–2. The first flag records a peg driven into the tree, the second a basket hung above ten handbreadths. This encodes the inference drawn in the Gemara, which it then sets against the view that forbids the sides of a tree. -/
namespace Talmud.PegBasketEruv
open Catalog

def paragraph1 : List String := ["יתד", "באילן", "ותלה", "בה", "כלכלה", "למעלה", "מעשרה", "טפחים", "אין", "עירובו", "עירוב", "למטה", "מי'", "טפחים", "עירובו", "עירוב"]
def paragraph2 : List String := ["טעמא", "דנעץ", "יתד", "באילן", "הא", "לא", "נעץ", "אפילו", "למטה", "מי'", "טפחים", "אין", "עירובו", "עירוב", "והא", "האי", "תנא", "דקאסר", "בצדדין", "וקשרי", "בצדי", "צדדין"]

def words : List String := paragraph1 ++ paragraph2
abbrev eruvValid (peg high : Bool) := peg && !high

theorem textualCase (h : Bool) :
    ((words.drop 5).take 6 = ["למעלה", "מעשרה", "טפחים", "אין", "עירובו", "עירוב"]) ∧
    (eruvValid true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 16).take 7 = ["טעמא", "דנעץ", "יתד", "באילן", "הא", "לא", "נעץ"]) ∧
    (eruvValid false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PegBasketEruv
