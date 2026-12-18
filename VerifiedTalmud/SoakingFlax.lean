import VerifiedTalmud.Catalog
/-! 104b:1. Flax; the flag says whether flax was soaking. Prohibited them. -/
namespace Talmud.SoakingFlax
open Catalog

def words : List String := ["תרו", "בה", "כיתנא", "אסר", "להו:"]

abbrev permitted2953 (flax : Bool) : Bool := !flax

theorem textualCase  :
    ((words.drop 0).take 3 = ["תרו", "בה", "כיתנא"]) ∧
    (permitted2953 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["אסר", "להו:"]) ∧
    (permitted2953 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoakingFlax
