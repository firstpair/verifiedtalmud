import VerifiedTalmud.Catalog
/-! 52b:14. Asked. By the sword. -/
namespace Talmud.BySword
open Catalog

def words : List String := ["ואימא", "דבריז", "ליה", "מיברז", "לפי", "חרב", "כתיב"]

abbrev sword4605 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואימא", "דבריז", "ליה", "מיברז"]) ∧
    (sword4605 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["לפי", "חרב", "כתיב"]) ∧
    (sword4605 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BySword
