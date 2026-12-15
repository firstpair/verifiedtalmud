import VerifiedTalmud.Catalog
/-! 119b:1–3. Separate the initial three stitches per loop from the launderer’s limits of two thick or three thin threads. Follow the aligned distinction between ordinary cloth and a cape. Only the latter permits working along the warp. -/
namespace Talmud.LimitsForCardersAndLaunderers
open Catalog

def paragraph1 : List String := ["ולא", "יטיל", "בו", "יותר", "משלשה", "חובין", "ולא", "יסרוק", "הבגד", "לשתיו", "אלא", "לערבו", "ומשויהו", "לארכו", "אבל", "לא", "לרחבו", "ואם", "בא", "להשוותו", "עד", "טפח", "רשאי"]
def paragraph2 : List String := ["אמר", "מר", "שני", "חוטין", "והאנן", "תנן", "שלש", "לא", "קשיא", "הא", "באלימי", "והא", "בקטיני:"]
def paragraph3 : List String := ["ולא", "יסרוק", "הבגד", "לשתיו", "אלא", "לערבו", "והתניא", "איפכא", "לא", "קשיא", "הא", "בגלימא", "הא", "בסרבלא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev threads (thin : Bool) := if thin then 3 else 2
abbrev warp (cape : Bool) := cape

theorem textualCase (n : Nat) :
    ((words.drop 0).take 6 = ["ולא", "יטיל", "בו", "יותר", "משלשה", "חובין"] ∧
     (words.drop 25).take 5 = ["שני", "חוטין", "והאנן", "תנן", "שלש"] ∧
     (words.drop 32).take 4 = ["הא", "באלימי", "והא", "בקטיני:"]) ∧
    ((n ≤ threads true ∧ ¬ n ≤ threads false) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  simp [threads]
  omega

theorem consequence (b : Bool) :
    ((words.drop 42).take 8 = ["והתניא", "איפכא", "לא", "קשיא", "הא", "בגלימא", "הא", "בסרבלא:"]) ∧
    (¬ (warp false = b ∧ warp true = b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LimitsForCardersAndLaunderers
