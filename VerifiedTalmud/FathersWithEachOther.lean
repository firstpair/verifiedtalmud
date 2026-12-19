import VerifiedTalmud.Catalog
/-! 28a:1–2. Fathers and sons. All the more. -/
namespace Talmud.FathersWithEachOther
open Catalog

def paragraph1 : List String := ["אשכחן", "אבות", "לבנים", "ובנים", "לאבות"]
def paragraph2 : List String := ["וכ\"ש", "אבות", "להדדי"]

def words : List String := paragraph1 ++ paragraph2
abbrev disqualified4627 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אשכחן", "אבות", "לבנים", "ובנים", "לאבות"]) ∧
    (disqualified4627 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["וכ\"ש", "אבות", "להדדי"]) ∧
    (disqualified4627 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FathersWithEachOther
