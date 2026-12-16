import VerifiedTalmud.Catalog
/-! 141b:19–20. In the objection, sending first enables acquisition by the owner’s courtyard. Otherwise the duty to send remains. Each branch supplies a distinct ground. Restrict to taking without sending. In the minor case the peace rule directs the father to return the eggs. The adult case retains the sending duty. -/
namespace Talmud.TheMinorAndTheWaysOfPeace
open Catalog

def paragraph19 : List String := ["אי", "הכי", "אמאי", "אסורות", "מפני", "דרכי", "שלום", "אי", "דשלחה", "גזל", "מעליא", "הוא", "אי", "דלא", "שלחה", "שלוחי", "בעי"]
def paragraph20 : List String := ["בקטן", "קטן", "בר", "דרכי", "שלום", "הוא", "הכי", "קאמר", "אביו", "של", "קטן", "חייב", "להחזיר", "לו", "מפני", "דרכי", "שלום"]

def words : List String := paragraph19 ++ paragraph20
inductive Ground165 where | theft | sending | peace deriving DecidableEq
open Ground165
abbrev adult165 (sent : Bool) := if sent then theft else sending
abbrev unsent165 (minor : Bool) := if minor then peace else adult165 false

theorem textualCase (s : Bool) :
    ((words.drop 7).take 10 = ["אי", "דשלחה", "גזל", "מעליא", "הוא", "אי", "דלא", "שלחה", "שלוחי", "בעי"]) ∧
    (adult165 s ≠ peace ∧ (adult165 s = theft ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    ((words.drop 17).take 1 = ["בקטן"] ∧
     (words.drop 25).take 9 = ["אביו", "של", "קטן", "חייב", "להחזיר", "לו", "מפני", "דרכי", "שלום"]) ∧
    ((unsent165 m = peace ↔ m = true) ∧ unsent165 false = sending) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheMinorAndTheWaysOfPeace
