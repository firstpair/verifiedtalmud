import VerifiedTalmud.Catalog
/-! 37a:10. Refuted. Refuted. -/
namespace Talmud.BerakhotRefuted
open Catalog

def words : List String := ["תיובתא:"]

abbrev refuted5663 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["תיובתא:"]) ∧
    (refuted5663 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["תיובתא:"]) ∧
    (refuted5663 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BerakhotRefuted
