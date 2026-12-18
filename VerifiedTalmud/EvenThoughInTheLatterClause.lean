import VerifiedTalmud.Catalog
/-! 88b:18. The flag says whether it says “even though”. “Even though.” -/
namespace Talmud.EvenThoughInTheLatterClause
open Catalog

def words : List String := ["הא", "מדקתני", "סיפא", "אע\"פ"]

abbrev implies3120 (evenThough : Bool) : Bool := evenThough

theorem textualCase  :
    ((words.drop 0).take 3 = ["הא", "מדקתני", "סיפא"]) ∧
    (implies3120 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["אע\"פ"]) ∧
    (implies3120 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenThoughInTheLatterClause
