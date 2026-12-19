import VerifiedTalmud.Catalog
/-! 25b:1. Not. No. -/
namespace Talmud.NotAccepted
open Catalog

def words : List String := ["לא", "הורצה"]

abbrev accepted5212 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["לא"]) ∧
    (accepted5212 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["הורצה"]) ∧
    (accepted5212 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAccepted
