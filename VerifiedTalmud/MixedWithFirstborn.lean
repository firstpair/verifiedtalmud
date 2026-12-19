import VerifiedTalmud.Catalog
/-! 71b:5–6. They graze until blemished. Sin and guilt offerings. -/
namespace Talmud.MixedWithFirstborn
open Catalog

def paragraph5 : List String := ["נתערבו", "בבכור", "ובמעשר", "ירעו", "עד", "שיסתאבו", "ויאכלו", "כבכור", "וכמעשר"]
def paragraph6 : List String := ["הכל", "יכולין", "להתערב", "חוץ", "מן", "החטאת", "והאשם:"]

def words : List String := paragraph5 ++ paragraph6
abbrev canMix3556 (sinOrGuilt : Bool) : Bool := !sinOrGuilt

theorem textualCase  :
    ((words.drop 3).take 3 = ["ירעו", "עד", "שיסתאבו"]) ∧
    (canMix3556 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["הכל", "יכולין", "להתערב", "חוץ", "מן", "החטאת", "והאשם:"]) ∧
    (canMix3556 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedWithFirstborn
