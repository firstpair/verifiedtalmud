import VerifiedTalmud.Catalog
/-! 163a:1. Count lines; with spaces each takes twice as much. Only the writing. -/
namespace Talmud.LinesWithTheirSpaces
open Catalog

def words : List String := ["הן", "ואוירן", "או", "דלמא", "הן", "ולא", "אוירן"]

abbrev measured2604 (withSpaces : Bool) (lines : Nat) : Nat := if withSpaces then 2 * lines else lines

theorem textualCase  :
    ((words.drop 0).take 2 = ["הן", "ואוירן"]) ∧
    (measured2604 true 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["או", "דלמא", "הן", "ולא", "אוירן"]) ∧
    (measured2604 false 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LinesWithTheirSpaces
