import VerifiedTalmud.Catalog
/-! 23a:1. Count the sides on which the expression is free. The animal comparison has two and the competing sea-monster comparison one. Strict preference over the one-sided analogy disappears if the second side is unavailable. A tie supplies no decision. -/
namespace Talmud.PreferenceForTheDoublyFreeAnalogy
open Catalog

def words : List String := ["וילפינן", "מופנה", "משני", "צדדין", "ולהכי", "אפניה", "רחמנא", "לבהמה", "משני", "צדדין", "כי", "היכי", "דלא", "נגמר", "מן", "מופנה", "מצד", "אחד"]

abbrev prefer443 (left right : Nat) := decide (right < left)

theorem textualCase  :
    ((words.drop 0).take 4 = ["וילפינן", "מופנה", "משני", "צדדין"]) ∧
    (prefer443 2 1 = true ∧ prefer443 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 10).take 8 = ["כי", "היכי", "דלא", "נגמר", "מן", "מופנה", "מצד", "אחד"]) ∧
    (prefer443 (1+n) 1 = true ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [prefer443]

end Talmud.PreferenceForTheDoublyFreeAnalogy
