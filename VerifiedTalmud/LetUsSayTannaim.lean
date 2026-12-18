import VerifiedTalmud.Catalog
/-! 12a:5. The flag says whether tannaim dispute it. Between tannaim. -/
namespace Talmud.LetUsSayTannaim
open Catalog

def words : List String := ["לימא", "כתנאי"]

abbrev disputed2661 (tannaim : Bool) : Bool := tannaim

theorem textualCase  :
    ((words.drop 0).take 1 = ["לימא"]) ∧
    (disputed2661 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["כתנאי"]) ∧
    (disputed2661 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LetUsSayTannaim
