import VerifiedTalmud.Catalog
/-! 63a:24. Following the aligned explanation, take mutual listening as the antecedent behavior. Apply classical contraposition to the warning. A logical countermodel tests the direction of the implication. The verse is cited for departure. -/
namespace Talmud.TheConsequenceOfNotListening
open Catalog

def words : List String := ["ואם", "אין", "עושין", "כן", "גורמין", "לשכינה", "שמסתלקת", "מישראל", "שנאמר", "(שיר", "השירים", "ח,", "יד)", "ברח", "דודי", "ודמה", "וגו'"]

abbrev teaching (listen depart : Prop) := ¬ listen → depart

theorem textualCase (listen depart : Prop) (h : teaching listen depart) (stays : ¬ depart) :
    ((words.drop 0).take 8 = ["ואם", "אין", "עושין", "כן", "גורמין", "לשכינה", "שמסתלקת", "מישראל"]) ∧
    (listen) := by
  refine ⟨by decide, ?_⟩
  exact Classical.byContradiction (fun absent => stays (h absent))

theorem consequence  :
    ((words.drop 13).take 4 = ["ברח", "דודי", "ודמה", "וגו'"]) ∧
    (teaching True True ∧ ¬ (True → ¬ True)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheConsequenceOfNotListening
