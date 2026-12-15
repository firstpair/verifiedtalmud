import VerifiedTalmud.Catalog
/-! 40b:6–7. Read the additional permission inclusively, leaving simultaneous additions outside the stated alternatives. The next question asks for the identity of the second speaker. This comparison leaves that attribution open. -/
namespace Talmud.FlourAndVinegarInTwoOrders
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "אין", "מוללין", "את", "הקדירה", "בפסח", "והרוצה", "שימלול", "נותן", "את", "הקמח", "ואח\"כ", "נותן", "את", "החומץ", "ויש", "אומרים", "אף", "נותן", "את", "החומץ", "ואח\"כ", "נותן", "את", "הקמח"]
def paragraph7 : List String := ["מאן", "י\"א"]

def words : List String := paragraph6 ++ paragraph7
abbrev first63 (flour vinegar : Nat) := flour < vinegar
abbrev some63 (flour vinegar : Nat) := first63 flour vinegar ∨ vinegar < flour

theorem textualCase (f v : Nat) :
    ((words.drop 9).take 7 = ["נותן", "את", "הקמח", "ואח\"כ", "נותן", "את", "החומץ"] ∧
     (words.drop 16).take 10 = ["ויש", "אומרים", "אף", "נותן", "את", "החומץ", "ואח\"כ", "נותן", "את", "הקמח"]) ∧
    ((some63 f v ∧ ¬ first63 f v) ↔ v < f) := by
  refine ⟨by decide, ?_⟩
  unfold some63 first63
  omega

theorem consequence (f v : Nat) :
    ((words.drop 16).take 10 = ["ויש", "אומרים", "אף", "נותן", "את", "החומץ", "ואח\"כ", "נותן", "את", "הקמח"]) ∧
    (some63 f v ↔ f ≠ v) := by
  refine ⟨by decide, ?_⟩
  unfold some63 first63
  omega

end Talmud.FlourAndVinegarInTwoOrders
