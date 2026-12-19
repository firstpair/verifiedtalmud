import VerifiedTalmud.Catalog
/-! 19a:1–2. To mundane. Bird pairs. -/
namespace Talmud.UntilLeavesToMundane
open Catalog

def paragraph1 : List String := ["עד", "שיצא", "מן", "הקדש", "לחול"]
def paragraph2 : List String := ["מן", "הקדש", "לקדש", "כגון", "לקח", "קיני", "זבים", "וקיני", "זבות", "וקיני", "יולדות"]

def words : List String := paragraph1 ++ paragraph2
abbrev misused5491 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["עד", "שיצא", "מן", "הקדש", "לחול"]) ∧
    (misused5491 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["מן", "הקדש", "לקדש"]) ∧
    (misused5491 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilLeavesToMundane
