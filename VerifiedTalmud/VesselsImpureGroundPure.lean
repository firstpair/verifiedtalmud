import VerifiedTalmud.Catalog
/-! 17b:1. The flag says whether in a vessel. Pure. -/
namespace Talmud.VesselsImpureGroundPure
open Catalog

def words : List String := ["(רבן)", "שמעון", "אומר", "בכלים", "טמאין", "בקרקע", "טהורין"]

abbrev impure3652 (vessel : Bool) : Bool := vessel

theorem textualCase  :
    ((words.drop 1).take 4 = ["שמעון", "אומר", "בכלים", "טמאין"]) ∧
    (impure3652 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["בקרקע", "טהורין"]) ∧
    (impure3652 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselsImpureGroundPure
