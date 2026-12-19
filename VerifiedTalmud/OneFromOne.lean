import VerifiedTalmud.Catalog
/-! 70a:7. Yes. One. -/
namespace Talmud.OneFromOne
open Catalog

def words : List String := ["אחת", "שמעון", "מאחת"]

abbrev count4968 : Nat := 1

theorem textualCase  :
    ((words.drop 0).take 1 = ["אחת"]) ∧
    (count4968 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["שמעון", "מאחת"]) ∧
    (count4968 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneFromOne
