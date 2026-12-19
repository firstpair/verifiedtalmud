import VerifiedTalmud.Catalog
/-! 46a:24. Yes. Rather. -/
namespace Talmud.RatherSo
open Catalog

def words : List String := ["אלא"]

abbrev rather4680 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אלא"]) ∧
    (rather4680 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["אלא"]) ∧
    (rather4680 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RatherSo
