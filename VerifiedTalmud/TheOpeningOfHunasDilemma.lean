import VerifiedTalmud.Catalog
/-! 45b:22. The page ends at the full patronymic. Keep the speaker’s title separate from the father’s name. Count the introductory verb and five words naming the questioner. No content of the question is inferred. -/
namespace Talmud.TheOpeningOfHunasDilemma
open Catalog

def words : List String := ["בעי", "רב", "הונא", "בריה", "דרב", "יהושע"]

abbrev nameTokens := words.drop 1

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 6 = ["בעי", "רב", "הונא", "בריה", "דרב", "יהושע"]) ∧
    (nameTokens.take 2 = ["רב","הונא"] ∧ nameTokens.drop 2 = ["בריה","דרב","יהושע"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 3).take 3 = ["בריה", "דרב", "יהושע"]) ∧
    (words.drop 6 = [] ∧ nameTokens.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOpeningOfHunasDilemma
