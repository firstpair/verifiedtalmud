import VerifiedTalmud.Catalog
/-! 8a:5. Yes. The source is asked. -/
namespace Talmud.WhenceDerived
open Catalog

def words : List String := ["גמ׳", "מנלן"]

abbrev asked3544 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["גמ׳"]) ∧
    (asked3544 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["מנלן"]) ∧
    (asked3544 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenceDerived
