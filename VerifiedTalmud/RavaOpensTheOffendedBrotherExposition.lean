import VerifiedTalmud.Catalog
/-! 23a:20. Separate the four-word question from the reference to Proverbs. The fragment juxtaposes the offended brother and a strong city. No identification of the brother occurs in these words. -/
namespace Talmud.RavaOpensTheOffendedBrotherExposition
open Catalog

def words : List String := ["דרש", "רבא", "מאי", "דכתיב", "(משלי", "יח,", "יט)", "אח", "נפשע", "מקרית", "עוז"]

abbrev expositor := «rava»
abbrev opening := words.take 4
abbrev verse := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["דרש", "רבא", "מאי", "דכתיב"] ∧
     (words.drop 4).take 3 = ["(משלי", "יח,", "יט)"]) ∧
    (expositor = «rava» ∧ opening = ["דרש","רבא","מאי","דכתיב"] ∧ (words.drop 4).take 3 = ["(משלי","יח,","יט)"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["אח", "נפשע", "מקרית", "עוז"]) ∧
    (verse.take 2 = ["אח","נפשע"] ∧ verse.drop 2 = ["מקרית","עוז"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaOpensTheOffendedBrotherExposition
