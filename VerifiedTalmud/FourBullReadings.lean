import VerifiedTalmud.Catalog
/-! 49b:4. The four speakers and the question whether “with a bull” includes the blood already collected. Rabbi Yitzḥak is called Nappaḥa in the next paragraph. -/
namespace Talmud.FourBullReadings
open Catalog

def words : List String := ["רבי", "חנינא", "אומר", "בפר", "ולא", "בדמו", "של", "פר", "וריש", "לקיש", "אמר", "בפר", "ואפילו", "בדמו", "של", "פר", "רבי", "אמי", "אמר", "בפר", "ולא", "בדמו", "של", "פר", "רבי", "יצחק", "אמר", "בפר", "ואפילו", "בדמו", "של", "פר"]

def includesBlood (p : Person) := decide (p = «rabbi-shimon-b-lakish» ∨ p = «rabbi-yitzhak-nappaha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 2 = ["רבי", "חנינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 2 = ["וריש", "לקיש"]) else
  if p = «rabbi-ammi» then decide ((words.drop 16).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 24).take 2 = ["רבי", "יצחק"]) else
  false

theorem pairing  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 3).take 5 = ["בפר", "ולא", "בדמו", "של", "פר"] ∧
     (words.drop 11).take 5 = ["בפר", "ואפילו", "בדמו", "של", "פר"]) ∧
    (includesBlood «rabbi-chanina-b-chama» = includesBlood «rabbi-ammi» ∧ includesBlood «rabbi-shimon-b-lakish» = includesBlood «rabbi-yitzhak-nappaha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem division  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 4).take 4 = ["ולא", "בדמו", "של", "פר"] ∧
     (words.drop 12).take 4 = ["ואפילו", "בדמו", "של", "פר"]) ∧
    ([«rabbi-chanina-b-chama», «rabbi-shimon-b-lakish», «rabbi-ammi», «rabbi-yitzhak-nappaha»].filter includesBlood = [«rabbi-shimon-b-lakish», «rabbi-yitzhak-nappaha»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourBullReadings
