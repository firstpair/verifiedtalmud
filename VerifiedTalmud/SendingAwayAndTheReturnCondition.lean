import VerifiedTalmud.Catalog
/-! 113b:7. Fix a sending away. Return here denotes the behavior in the passage associated with lack of understanding. Test only this criterion. The difference isolates the case excluded in the exposition without asserting sufficiency for divorce. -/
namespace Talmud.SendingAwayAndTheReturnCondition
open Catalog

def words : List String := ["ותנא", "דבי", "רבי", "ישמעאל", "(דברים", "כד,", "א)", "ושלחה", "מביתו", "מי", "שמשלחה", "ואינה", "חוזרת", "יצתה", "זו", "שמשלחה", "וחוזרת"]

abbrev passes (sent returns : Bool) := sent && !returns

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 6 = ["ושלחה", "מביתו", "מי", "שמשלחה", "ואינה", "חוזרת"]) ∧
    (passes true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 4 = ["יצתה", "זו", "שמשלחה", "וחוזרת"]) ∧
    (passes s r ≠ s ↔ s = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.SendingAwayAndTheReturnCondition
