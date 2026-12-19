import VerifiedTalmud.Catalog
/-! 60b:1. Retroactively. Going forward. -/
namespace Talmud.RetroactiveOrForward
open Catalog

def words : List String := ["כאן", "למפרע", "כאן", "להבא"]

abbrev cases3611 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["כאן", "למפרע"]) ∧
    (cases3611 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["כאן", "להבא"]) ∧
    (cases3611 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RetroactiveOrForward
