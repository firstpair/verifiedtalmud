import VerifiedTalmud.Catalog
/-! 72b:9. The flags mark that the buyer stipulated the higher rate and that Rabbi Yehuda’s view is applied. With the stipulation, the buyer may claim at the rate most favorable to him. Rabbi Yehuda, the Tanna of the Mishnah, lets the buyer say “give me at this rate or return my money” even without the stipulation; the first Tanna does not. -/
namespace Talmud.PriceFixedOnceTheMarketRateIsOut
open Catalog

def words : List String := ["ופוסק", "עמו", "בשער", "הגבוה", "רבי", "יהודה", "אומר", "אע\"פ", "שלא", "פסק", "עמו", "בשער", "הגבוה", "יכול", "לומר", "תן", "לי", "כזה", "או", "תן", "לי", "את", "מעותי:"]

abbrev mayClaimHighRate (stipulated yehuda : Bool) : Bool := stipulated || yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["ופוסק", "עמו", "בשער", "הגבוה"]) ∧
    (mayClaimHighRate true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 9 = ["רבי", "יהודה", "אומר", "אע\"פ", "שלא", "פסק", "עמו", "בשער", "הגבוה"]) ∧
    (mayClaimHighRate false true = true ∧ mayClaimHighRate false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriceFixedOnceTheMarketRateIsOut
