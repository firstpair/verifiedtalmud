import VerifiedTalmud.Catalog
/-! 16b:1. Detached then attached; asked here. Its status for slaughter. -/
namespace Talmud.DetachedThenAttachedBlade
open Catalog

def words : List String := ["תלוש", "ולבסוף", "חברו", "לענין", "שחיטה", "מאי"]

abbrev resolvedHere3330 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["תלוש", "ולבסוף", "חברו"]) ∧
    (resolvedHere3330 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["לענין", "שחיטה", "מאי"]) ∧
    (resolvedHere3330 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DetachedThenAttachedBlade
