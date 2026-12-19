import VerifiedTalmud.Catalog
/-! 20a:1. Yes. Once. -/
namespace Talmud.LashedOnce
open Catalog

def words : List String := ["לוקה", "אחת"]

abbrev count4393 : Nat := 1

theorem textualCase  :
    ((words.drop 0).take 1 = ["לוקה"]) ∧
    (count4393 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["אחת"]) ∧
    (count4393 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LashedOnce
