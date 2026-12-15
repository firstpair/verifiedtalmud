import VerifiedTalmud.Catalog
/-! 47a:4. Compare the immediate contexts of the two day numbers, including the negation. Check both name pairings to avoid interpreting the ruling as depending on the ordinal alone. -/
namespace Talmud.FestivalTimeBlessingOnTheLastDay
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן", "אומרים", "זמן", "בשמיני", "של", "חג", "ואין", "אומרים", "זמן", "בשביעי", "של", "פסח"]

abbrev preceding66 (w : String) := (words.take (words.idxOf w)).reverse.take 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["אומרים", "זמן", "בשמיני", "של", "חג"] ∧
     (words.drop 8).take 6 = ["ואין", "אומרים", "זמן", "בשביעי", "של", "פסח"]) ∧
    (preceding66 "בשביעי" = ["זמן","אומרים","ואין"] ∧ preceding66 "בשמיני" = ["זמן","אומרים","יוחנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 3 = ["בשמיני", "של", "חג"] ∧
     (words.drop 11).take 3 = ["בשביעי", "של", "פסח"]) ∧
    ((words.drop (words.idxOf "בשמיני")).take 3 = ["בשמיני","של","חג"] ∧ words.drop (words.idxOf "בשביעי") = ["בשביעי","של","פסח"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalTimeBlessingOnTheLastDay
