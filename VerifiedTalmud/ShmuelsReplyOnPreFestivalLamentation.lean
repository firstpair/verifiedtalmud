import VerifiedTalmud.Catalog
/-! 8a:20. The page closes with a conjunction and Shmuel’s attribution. His reason begins on 8b. Read with the immediately preceding incident and 8b.1. The first concern is expenditure of pilgrimage funds. Shmuel invokes lingering grief within thirty days. Hold timing fixed and vary payment. -/
namespace Talmud.ShmuelsReplyOnPreFestivalLamentation
open Catalog

def words : List String := ["ושמואל", "אמר"]

abbrev concerns122 (paid recent : Bool) := (paid,recent)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["ושמואל", "אמר"]) ∧
    (words = ["ושמואל","אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 2 = ["ושמואל", "אמר"]) ∧
    ((concerns122 p true).1 ≠ (concerns122 p true).2 ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShmuelsReplyOnPreFestivalLamentation
