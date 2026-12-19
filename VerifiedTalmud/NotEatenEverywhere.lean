import VerifiedTalmud.Catalog
/-! 38b:9. Asked. Not eaten everywhere. -/
namespace Talmud.NotEatenEverywhere
open Catalog

def words : List String := ["ותיפוק", "ליה", "דאינן", "נאכלות", "בכל", "מושבות"]

abbrev derive4219 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ותיפוק", "ליה"]) ∧
    (derive4219 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["דאינן", "נאכלות", "בכל", "מושבות"]) ∧
    (derive4219 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotEatenEverywhere
