import VerifiedTalmud.Catalog
/-! 69b:15–16. He is one among several and counts as their guest. One is a guest of five, but five are not guests of one. -/
namespace Talmud.OneGuestAmongFive
open Catalog

def paragraph15 : List String := ["ושלהן", "מותר", "לו", "ולהן", "מאי", "טעמא", "דהוי", "אורח", "לגבייהו:"]
def paragraph16 : List String := ["נתנו", "לו", "רשותן", "הוא", "מותר", "והן", "אסורין:", "ונהוי", "אינהו", "לגביה", "כי", "אורחין", "חד", "לגבי", "חמשה", "הוי", "אורח", "חמשה", "לגבי", "חד", "לא", "הוי", "אורח"]

def words : List String := paragraph15 ++ paragraph16
abbrev guest (visitors hosts : Nat) : Bool := decide (visitors < hosts)

theorem textualCase  :
    ((words.drop 6).take 3 = ["דהוי", "אורח", "לגבייהו:"]) ∧
    (guest 1 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 11 = ["חד", "לגבי", "חמשה", "הוי", "אורח", "חמשה", "לגבי", "חד", "לא", "הוי", "אורח"]) ∧
    (guest 1 5 = true ∧ guest 5 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneGuestAmongFive
