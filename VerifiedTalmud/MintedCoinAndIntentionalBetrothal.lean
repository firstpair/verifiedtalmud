import VerifiedTalmud.Catalog
/-! 9b:7. The candidate inference links a minted coin redemption requirement to ineffectiveness of intentional betrothal with the produce. Take both the coin requirement and the cited effectiveness of intentional betrothal as given in the objection. -/
namespace Talmud.MintedCoinAndIntentionalBetrothal
open Catalog

def words : List String := ["והרי", "מעשר", "שהקפידה", "עליו", "תורה", "בכסף", "צורי", "ותנן", "רבי", "יהודה", "אומר", "במזיד", "קידש"]

abbrev restrictive (requiresCoin effective : Bool) := requiresCoin = true → effective = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (effective : Bool) (h : restrictive true effective) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["והרי", "מעשר", "שהקפידה", "עליו", "תורה", "בכסף", "צורי"]) ∧
    (effective = false) := by
  refine ⟨by decide, ?_⟩
  exact h rfl

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 6 = ["ותנן", "רבי", "יהודה", "אומר", "במזיד", "קידש"]) ∧
    (¬ restrictive true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MintedCoinAndIntentionalBetrothal
