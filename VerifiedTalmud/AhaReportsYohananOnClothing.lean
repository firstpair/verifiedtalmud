import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 113b:14. Follow the aligned reading Rabbi Aḥa bar Abba for the abbreviated opening and leave his identification with other namesakes open. Keep the formula up to the end of this page separate from the question on the next page. -/
namespace Talmud.AhaReportsYohananOnClothing
open Catalog

def words : List String := ["א\"ר", "אחא", "בר", "אבא", "אמר", "רבי", "יוחנן"]

abbrev reporter := (words.drop 1).take 3
abbrev authority := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-bar-abba-shabbat» then decide ((words.drop 1).take 3 = ["אחא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-aha-bar-abba-shabbat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 6 = ["אחא", "בר", "אבא", "אמר", "רבי", "יוחנן"]) ∧
    (reporter = ["אחא","בר","אבא"] ∧ authority = ["רבי","יוחנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-aha-bar-abba-shabbat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 3 = ["אמר", "רבי", "יוחנן"]) ∧
    (words.drop 4 = ["אמר","רבי","יוחנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhaReportsYohananOnClothing
