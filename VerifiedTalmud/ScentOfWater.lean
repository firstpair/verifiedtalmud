import VerifiedTalmud.Catalog
/-! 71b:1. Buds. Like a plant. -/
namespace Talmud.ScentOfWater
open Catalog

def words : List String := ["(איוב", "יד,", "ט)", "מריח", "מים", "יפריח", "ועשה", "קציר", "כמו", "נטע"]

abbrev bud4755 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["מריח", "מים", "יפריח"]) ∧
    (bud4755 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ועשה", "קציר", "כמו", "נטע"]) ∧
    (bud4755 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScentOfWater
