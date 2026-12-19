import VerifiedTalmud.Catalog
/-! 155a:13. Yes. Yes. -/
namespace Talmud.ComeHearCutting
open Catalog

def words : List String := ["תא", "שמע", "מחתכין"]

abbrev cut5436 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["תא", "שמע"]) ∧
    (cut5436 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["מחתכין"]) ∧
    (cut5436 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ComeHearCutting
