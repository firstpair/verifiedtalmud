import VerifiedTalmud.Catalog
/-! 96b:16. Pair by pair. Man and woman. -/
namespace Talmud.FoundTefillinPairs
open Catalog

def words : List String := ["דתניא", "המוצא", "תפילין", "מכניסן", "זוג", "זוג", "אחד", "האיש", "ואחד", "האשה"]

abbrev pairs4934 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["המוצא", "תפילין", "מכניסן", "זוג", "זוג"]) ∧
    (pairs4934 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אחד", "האיש", "ואחד", "האשה"]) ∧
    (pairs4934 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundTefillinPairs
