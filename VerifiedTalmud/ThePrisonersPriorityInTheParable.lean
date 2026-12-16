import VerifiedTalmud.Catalog
/-! 9b:2. Represent the expressed priority by comparing release dates before money. Today is zero and tomorrow one. This is a model of the preference in the parable. Under the chosen ordering no amount attached to the later release changes which date is preferred. -/
namespace Talmud.ThePrisonersPriorityInTheParable
open Catalog

def words : List String := ["אמרו", "לו", "ולואי", "שנצא", "בעצמנו", "משל", "לאדם", "שהיה", "חבוש", "בבית", "האסורים", "והיו", "אומרים", "לו", "בני", "אדם", "מוציאין", "אותך", "למחר", "מבית", "האסורין", "ונותנין", "לך", "ממון", "הרבה", "ואומר", "להם", "בבקשה", "מכם", "הוציאוני", "היום", "ואיני", "מבקש", "כלום:"]

abbrev prefers105 (day money otherDay otherMoney : Nat) := day < otherDay ∨ (day = otherDay ∧ otherMoney < money)

theorem textualCase (gift : Nat) :
    ((words.drop 16).take 9 = ["מוציאין", "אותך", "למחר", "מבית", "האסורין", "ונותנין", "לך", "ממון", "הרבה"] ∧
     (words.drop 29).take 5 = ["הוציאוני", "היום", "ואיני", "מבקש", "כלום:"]) ∧
    (prefers105 0 0 1 gift) := by
  refine ⟨by decide, ?_⟩
  unfold prefers105
  omega

theorem consequence (a b x y : Nat) :
    ((words.drop 18).take 1 = ["למחר"] ∧
     (words.drop 29).take 5 = ["הוציאוני", "היום", "ואיני", "מבקש", "כלום:"]) ∧
    (a < b → prefers105 a x b y ∧ ¬ prefers105 b y a x) := by
  refine ⟨by decide, ?_⟩
  unfold prefers105
  omega

end Talmud.ThePrisonersPriorityInTheParable
