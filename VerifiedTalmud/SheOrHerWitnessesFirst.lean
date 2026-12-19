import VerifiedTalmud.Catalog
/-! 45a:3. Asked. To stoning. -/
namespace Talmud.SheOrHerWitnessesFirst
open Catalog

def words : List String := ["היא", "וזוממיה", "ס\"ד", "אלא", "או", "היא", "או", "זוממיה", "מקדימין", "לבית", "הסקילה"]

abbrev first5162 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["היא", "וזוממיה", "ס\"ד"]) ∧
    (first5162 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["מקדימין", "לבית", "הסקילה"]) ∧
    (first5162 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheOrHerWitnessesFirst
