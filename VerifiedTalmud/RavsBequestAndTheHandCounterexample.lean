import VerifiedTalmud.Catalog
/-! 7b:4. Keep the imperative and recipient fixed. Only the object changes from hair to hand. Represent any decision ignoring the object by one truth value. This formalizes the objection and leaves the answer open. -/
namespace Talmud.RavsBequestAndTheHandCounterexample
open Catalog

def words : List String := ["האשה", "שנהרגה", "וכו':", "ואמאי", "איסורי", "הנאה", "נינהו", "אמר", "רב", "באומרת", "תנו", "שערי", "לבתי", "אילו", "אמרה", "תנו", "ידי", "לבתי", "מי", "יהבינן", "לה"]

abbrev speaker := «rav»
inductive ObjectKind where | hair | hand deriving DecidableEq
abbrev request (o : ObjectKind) := ["תנו",if o == .hair then "שערי" else "ידי","לבתי"]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["אמר", "רב", "באומרת", "תנו", "שערי", "לבתי"] ∧
     (words.drop 13).take 5 = ["אילו", "אמרה", "תנו", "ידי", "לבתי"]) ∧
    (speaker = «rav» ∧ (request .hair).head? = (request .hand).head? ∧ (request .hair).getLast? = (request .hand).getLast? ∧ request .hair ≠ request .hand) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (grant : Option String → Option String → Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 3 = ["תנו", "שערי", "לבתי"] ∧
     (words.drop 15).take 6 = ["תנו", "ידי", "לבתי", "מי", "יהבינן", "לה"]) ∧
    (¬ (grant (request .hair).head? (request .hair).getLast? = true ∧ grant (request .hand).head? (request .hand).getLast? = false)) := by
  refine ⟨by decide, ?_⟩
  intro h; exact Bool.noConfusion (h.1.symm.trans h.2)

end Talmud.RavsBequestAndTheHandCounterexample
