import VerifiedTalmud.Catalog
/-! 23b:21. Distinguish Ravin’s arrival from the attribution to Rabbi Yoḥanan. The final word designates the first clause. Its explanation continues beyond this paragraph. -/
namespace Talmud.RavinIntroducesTheFirstClause
open Catalog

def words : List String := ["כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "רישא"]

abbrev arrival := words.take 3
abbrev report := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["כי", "אתא", "רבין"] ∧
     (words.drop 3).take 3 = ["אמר", "רבי", "יוחנן"]) ∧
    (arrival.getLast? = some "רבין" ∧ report.take 3 = ["אמר","רבי","יוחנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["אמר", "רבי", "יוחנן", "רישא"]) ∧
    (report.drop 3 = ["רישא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinIntroducesTheFirstClause
