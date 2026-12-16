import VerifiedTalmud.Catalog
/-! 15b:30. One reporting word and four words identifying the speaker precede the question. Its two remaining words ask why things are juxtaposed. The verb ends the page. The items compared belong to the continuation on 16a. -/
namespace Talmud.TheJuxtapositionQuestionAtThePageBreak
open Catalog

def words : List String := ["ואמר", "רבי", "חמא", "ברבי", "חנינא", "למה", "נסמכו"]

abbrev named106 := (words.drop 1).take 4
abbrev question106 := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 4 = ["רבי", "חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 0).take 5 = ["ואמר", "רבי", "חמא", "ברבי", "חנינא"] ∧
     (words.drop 5).take 2 = ["למה", "נסמכו"]) ∧
    (named106.length = 4 ∧ words.take 1 ++ named106 ++ question106 = words ∧ question106.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 5).take 2 = ["למה", "נסמכו"]) ∧
    (words.drop (1 + named106.length + 2) = [] ∧ words.getLast? = question106[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheJuxtapositionQuestionAtThePageBreak
