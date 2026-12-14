import VerifiedTalmud.Catalog
/-! 63a:12. The first flag marks Rabbi Yannai’s principle that produce and its value are interchangeable, the second that the seller has the produce. The words continue on 63b:1, where Rava concludes that one may fix a price at the market rate even without produce; the definition encodes that conclusion. The flags are as before. Without the principle, the arrangement would depend on the seller having the produce. -/
namespace Talmud.NowThatRabbiYannaiSaid
open Catalog

def words : List String := ["אמר", "רבא", "השתא", "דאמר", "רבי", "ינאי"]

abbrev marketRateAllowed (yannaiPrinciple hasProduce : Bool) := yannaiPrinciple || hasProduce

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "השתא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 3).take 3 = ["דאמר", "רבי", "ינאי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 2).take 4 = ["השתא", "דאמר", "רבי", "ינאי"]) ∧
    (marketRateAllowed true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (marketRateAllowed false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NowThatRabbiYannaiSaid
