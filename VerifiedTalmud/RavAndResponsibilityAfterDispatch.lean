import VerifiedTalmud.Catalog
/-! 63b:6–7. In a timeline where dispatch ends recall and receipt ends responsibility for the dispatched sum, the conjunction in Rav’s statement describes exactly the interval between dispatch and arrival. Once the sum is sent, the recall decision is the same on either side of receipt. No function of that decision alone reproduces responsibility over the modeled timeline. -/
namespace Talmud.RavAndResponsibilityAfterDispatch
open Catalog

def paragraph6 : List String := ["למימרא", "דמספקא", "ליה", "לרב", "אי", "הולך", "כזכי", "דמי", "אי", "לאו", "כזכי", "דמי", "והא", "אתמר", "הולך", "מנה", "לפלוני", "שאני", "חייב", "לו", "אמר", "רב", "חייב", "באחריותו", "ואם", "בא", "לחזור", "אינו", "חוזר"]
def paragraph7 : List String := ["התם", "ספק", "ממונא", "לקולא", "הכא", "ספק", "איסורא", "לחומרא"]

def words : List String := paragraph6 ++ paragraph7
def responsibility (sent arrived : Bool) := sent && !arrived
def mayRecall (sent : Bool) := !sent

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 20).take 3 = ["אמר", "רב", "חייב"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 14).take 6 = ["הולך", "מנה", "לפלוני", "שאני", "חייב", "לו"] ∧
     (words.drop 22).take 7 = ["חייב", "באחריותו", "ואם", "בא", "לחזור", "אינו", "חוזר"]) ∧
    ((responsibility s a = true ∧ mayRecall s = false) ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["אי", "הולך", "כזכי", "דמי"] ∧
     (words.drop 22).take 7 = ["חייב", "באחריותו", "ואם", "בא", "לחזור", "אינו", "חוזר"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a, f (mayRecall true) = responsibility true a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.RavAndResponsibilityAfterDispatch
