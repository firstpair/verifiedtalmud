import VerifiedTalmud.Catalog
/-! 57b:18. The flag says whether the animal is unblemished. Unblemished animals. -/
namespace Talmud.OnlyUnblemished
open Catalog

def words : List String := ["ואין", "לי", "אלא", "תמימים"]

abbrev derived3092 (unblemished : Bool) : Bool := unblemished

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואין", "לי"]) ∧
    (derived3092 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["אלא", "תמימים"]) ∧
    (derived3092 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyUnblemished
