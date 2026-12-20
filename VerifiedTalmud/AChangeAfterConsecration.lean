import VerifiedTalmud.Catalog
import VerifiedTalmud.InitialAndPresentFitness
/-! 113b:22, 113b:23. Assume the animal was otherwise eligible and the disqualifying act has occurred by the time of the outside service. Use strict precedence for earlier valid consecration. Apply the two conditions from the preceding mishna. In the reply’s sequence, original fitness passes although fitness at service fails. This distinguishes an original defect from one acquired later. -/
namespace Talmud.AChangeAfterConsecration
open Catalog

def paragraph22 : List String := ["הרובע", "והנרבע:"]
def paragraph23 : List String := ["והא", "נמי", "תיפוק", "לי", "מפתח", "אהל", "מועד"]
def context114ap1 : List String := ["בשלמא", "רובע", "ונרבע", "משכחת", "ליה", "דאקדשינהו", "מעיקרא", "והדר", "רבעו"]
def context112ap13 : List String := ["הרובע", "והנרבע", "והמוקצה", "והנעבד", "והמחיר", "[והאתנן]", "והכלאים", "והטריפה", "ויוצא", "דופן", "שהקריבן", "בחוץ", "פטור"]
def words : List String := paragraph22 ++ paragraph23

open InitialAndPresentFitness
def history (consecrated disqualified : Nat) :=
  decide (consecrated < disqualified)

theorem laterEvent (c d : Nat) :
    ((context112ap13.drop 0).take 2 = ["הרובע", "והנרבע"] ∧
     (words.drop 0).take 2 = ["הרובע", "והנרבע:"]) ∧
    (history c d = true ↔ c < d) := by
  refine ⟨by decide, ?_⟩
  simp [history]

theorem twoVerses (c d : Nat) :
    ((context114ap1.drop 5).take 4 = ["דאקדשינהו", "מעיקרא", "והדר", "רבעו"] ∧
     (words.drop 2).take 7 = ["והא", "נמי", "תיפוק", "לי", "מפתח", "אהל", "מועד"]) ∧
    (history c d ≠ usedOutside (history c d) false ↔ c < d) := by
  refine ⟨by decide, ?_⟩
  simp [history, usedOutside]

end Talmud.AChangeAfterConsecration
