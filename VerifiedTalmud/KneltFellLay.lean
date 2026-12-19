import VerifiedTalmud.Catalog
/-! 105b:1. Knelt, fell. Lay. -/
namespace Talmud.KneltFellLay
open Catalog

def words : List String := ["כרע", "נפל", "שכב", "וגו'"]

abbrev verbs3621 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 2 = ["כרע", "נפל"]) ∧
    (verbs3621 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["שכב", "וגו'"]) ∧
    (verbs3621 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KneltFellLay
