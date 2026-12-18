import VerifiedTalmud.Catalog
/-! 69b:6. In the past tense. Anything picked. -/
namespace Talmud.AnythingThatWasPicked
open Catalog

def words : List String := ["אלא", "לעולם", "כל", "הנלקט"]

abbrev pastTense2885 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אלא", "לעולם"]) ∧
    (pastTense2885 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["כל", "הנלקט"]) ∧
    (pastTense2885 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnythingThatWasPicked
