import VerifiedTalmud.Catalog
/-! 31a:13. The flag says whether sealed. Raised. -/
namespace Talmud.SealedBarrelsPermitted
open Catalog

def words : List String := ["וסתומות", "מותרות", "ורמינהי"]

abbrev permitted3392 (sealed : Bool) : Bool := sealed

theorem textualCase  :
    ((words.drop 0).take 2 = ["וסתומות", "מותרות"]) ∧
    (permitted3392 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["ורמינהי"]) ∧
    (permitted3392 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SealedBarrelsPermitted
