import VerifiedTalmud.Catalog
/-! 30a:1. Present. We were three. -/
namespace Talmud.ThreeOfUsWereSeated
open Catalog

def words : List String := ["וכל", "לישני", "דבי", "דינא", "ולא", "הוה", "כתב", "בה", "במותב", "תלתא", "הוינא", "וחד", "ליתוהי"]

abbrev judges3744 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכל", "לישני", "דבי", "דינא"]) ∧
    (judges3744 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["ולא", "הוה", "כתב", "בה", "במותב", "תלתא", "הוינא"]) ∧
    (judges3744 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOfUsWereSeated
