import VerifiedTalmud.Catalog
/-! 96b:10. After naming Rami bar Hama as questioner the text introduces a husband and his wife’s property. The final two words ask who committed misuse. The interrogative and verb exhaust the remaining words. Treating the husband as the answer would turn the case description into a ruling. -/
namespace Talmud.RamiBarHamasUnassignedLiability
open Catalog

def words : List String := ["בעי", "רמי", "בר", "חמא", "בעל", "בנכסי", "אשתו", "מי", "מעל"]

abbrev inquiry107 := words.drop 4
abbrev setting107 := inquiry107.take 3

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"] ∧
     (words.drop 4).take 3 = ["בעל", "בנכסי", "אשתו"] ∧
     (words.drop 7).take 2 = ["מי", "מעל"]) ∧
    (words.take 4 ++ setting107 = words.take 7 ∧ inquiry107.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 5 = ["בעל", "בנכסי", "אשתו", "מי", "מעל"]) ∧
    (inquiry107.drop setting107.length = (words.reverse.take 2).reverse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RamiBarHamasUnassignedLiability
