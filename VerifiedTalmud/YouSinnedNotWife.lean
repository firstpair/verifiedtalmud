import VerifiedTalmud.Catalog
/-! 6a:3. In you. Not. -/
namespace Talmud.YouSinnedNotWife
open Catalog

def words : List String := ["אלא", "בך", "חטא", "ולא", "באשתך", "חטא"]

abbrev wife5432 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "בך", "חטא"]) ∧
    (wife5432 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["ולא", "באשתך", "חטא"]) ∧
    (wife5432 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YouSinnedNotWife
