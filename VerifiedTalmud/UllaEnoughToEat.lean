import VerifiedTalmud.Catalog
/-! 87b:23. Ulla. Enough to eat. -/
namespace Talmud.UllaEnoughToEat
open Catalog

def words : List String := ["עולא", "אמר", "כדי", "שיאכלו"]

abbrev measure3654 : String := "enough to eat"

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["עולא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 2 = ["עולא", "אמר"]) ∧
    (measure3654 = "enough to eat") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 2 = ["כדי", "שיאכלו"]) ∧
    (measure3654 = "enough to eat") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllaEnoughToEat
