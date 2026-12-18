import VerifiedTalmud.Catalog
/-! 139b:21. It offers a proof from a baraita; the flag says whether one is offered. Not before the proof is heard. -/
namespace Talmud.ComeAndHearOnTheNest
open Catalog

def words : List String := ["ת\"ש"]

abbrev offered2509 (proof : Bool) : Bool := proof

theorem textualCase  :
    ((words.drop 0).take 1 = ["ת\"ש"]) ∧
    (offered2509 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ת\"ש"]) ∧
    (offered2509 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ComeAndHearOnTheNest
