import VerifiedTalmud.Catalog
/-! 112a:1. Yes. Despises her. -/
namespace Talmud.DespisingHer
open Catalog

def words : List String := ["מיבזז", "בזיז", "מינה"]

abbrev despises3963 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מיבזז"]) ∧
    (despises3963 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בזיז", "מינה"]) ∧
    (despises3963 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DespisingHer
