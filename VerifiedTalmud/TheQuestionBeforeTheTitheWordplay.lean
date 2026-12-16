import VerifiedTalmud.Catalog
/-! 8b:17. The attribution is followed only by the introduction of the verse. Deuteronomy 14:22 appears at the beginning of 9a. Transcribe the verse and gloss from 9a as separate lists. The gloss preserves the first word and introduces the purpose marker before the word interpreted as becoming wealthy. -/
namespace Talmud.TheQuestionBeforeTheTitheWordplay
open Catalog

def words : List String := ["וא\"ר", "יוחנן", "מאי", "דכתיב"]

abbrev verse297 := ["עשר","תעשר"]
abbrev gloss297 := ["עשר","בשביל","שתתעשר"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["וא\"ר", "יוחנן", "מאי", "דכתיב"]) ∧
    (words.drop 2 = ["מאי","דכתיב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 2 = ["מאי", "דכתיב"]) ∧
    (verse297.take 1 = gloss297.take 1 ∧ gloss297.drop 1 = ["בשביל","שתתעשר"] ∧ verse297.getLast? ≠ gloss297.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheQuestionBeforeTheTitheWordplay
