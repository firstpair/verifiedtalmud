import VerifiedTalmud.Catalog
/-! 33a:7. The flag says whether it was set aside. Once set aside, it stays. -/
namespace Talmud.ExposedAgain
open Catalog

def words : List String := ["והוינן", "בה", "כי", "חזר", "ונתגלה", "אמאי", "חייב", "לכסות", "הואיל", "ואידחי", "אידחי"]

abbrev cover2788 (deferred : Bool) : Bool := !deferred

theorem textualCase  :
    ((words.drop 2).take 6 = ["כי", "חזר", "ונתגלה", "אמאי", "חייב", "לכסות"]) ∧
    (cover2788 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["הואיל", "ואידחי", "אידחי"]) ∧
    (cover2788 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExposedAgain
