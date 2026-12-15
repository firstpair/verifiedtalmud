import VerifiedTalmud.Catalog
/-! 25a:11. Check the two actual tokens following the introductory words for adjacent repetition. Compare the structure of the two excerpts independently of the words being repeated. -/
namespace Talmud.TheTwoRepeatedResponses
open Catalog

def words : List String := ["אמר", "רבי", "זירא", "האומר", "שמע", "שמע", "כאומר", "מודים", "מודים", "דמי"]

abbrev firstPair := (words.drop 4).take 2
abbrev secondPair := (words.drop 7).take 2
abbrev doubled (xs : List String) := xs.length = 2 ∧ xs.head? = xs.getLast?

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבי", "זירא", "האומר", "שמע", "שמע"]) ∧
    (doubled firstPair) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 6).take 4 = ["כאומר", "מודים", "מודים", "דמי"]) ∧
    (doubled secondPair ∧ firstPair ≠ secondPair) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoRepeatedResponses
