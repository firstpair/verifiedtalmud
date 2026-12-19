import VerifiedTalmud.Catalog
/-! 45a:26. Yes. Said. -/
namespace Talmud.HeSaidToHim
open Catalog

def words : List String := ["א\"ל"]

abbrev said4749 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["א\"ל"]) ∧
    (said4749 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["א\"ל"]) ∧
    (said4749 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeSaidToHim
