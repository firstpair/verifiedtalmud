import VerifiedTalmud.Catalog
/-! 50a:12–13. Poured stream does not connect. Zifim honey and batter connect. -/
namespace Talmud.PouredLiquidException
open Catalog

def paragraph12 : List String := ["תנן", "כל", "הנצוק", "טהור"]
def paragraph13 : List String := ["חוץ", "מדבש", "הזיפים", "והצפיחית"]

def words : List String := paragraph12 ++ paragraph13
abbrev connects4457 (thickHoneyOrBatter : Bool) : Bool := thickHoneyOrBatter

theorem textualCase  :
    ((words.drop 0).take 4 = ["תנן", "כל", "הנצוק", "טהור"]) ∧
    (connects4457 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["חוץ", "מדבש", "הזיפים", "והצפיחית"]) ∧
    (connects4457 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PouredLiquidException
