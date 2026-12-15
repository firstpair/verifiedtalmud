import VerifiedTalmud.Catalog
/-! 70a:8–10. The number counts other residents who joined the eiruv and remain. Rabba (bar Naḥmani) sets the clause where there was such a partner and he died, so that no other remains and renouncing to one suffices. From the latter clause it infers that the partner is present, and with one present Rabba’s reading would not let renouncing to one suffice; the Gemara then answers that each clause may speak of its own case. -/
namespace Talmud.RenouncingToOneWhosePartnerDied
open Catalog

def paragraph8 : List String := ["ורבה", "הכא", "במאי", "עסקינן", "דהוה", "ומית"]
def paragraph9 : List String := ["אי", "דהוה", "ומית", "אימא", "סיפא", "אבל", "אין", "אחד", "שעירב", "נותן", "רשותו", "לאחד", "שלא", "עירב", "ואי", "דהוה", "ומית", "אמאי", "לא"]
def paragraph10 : List String := ["אלא", "פשיטא", "דאיתיה", "ומדסיפא", "איתיה", "רישא", "נמי", "איתיה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev permitsOne (othersRemaining : Nat) : Bool := othersRemaining == 0

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 4 = ["ורבה", "הכא", "במאי", "עסקינן"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 5 = ["הכא", "במאי", "עסקינן", "דהוה", "ומית"]) ∧
    (permitsOne 0 = true ∧ permitsOne 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 25).take 3 = ["אלא", "פשיטא", "דאיתיה"]) ∧
    (n ≥ 1 → permitsOne n = false) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [permitsOne]
  omega

end Talmud.RenouncingToOneWhosePartnerDied
