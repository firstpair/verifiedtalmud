import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 72b:10. Preserve both reports as alternatives. The spelling רבה identifies Rabba bar Ulla. The editorial choice of speaker leaves the word נתעב in the description and its supporting verse. -/
namespace Talmud.AlternativeSpeakersOnTheVerseFromJob
open Catalog

def words : List String := ["(אמר)", "אביי", "ואיתימא", "רבה", "בר", "עולא", "נקרא", "נתעב", "שנאמר", "(איוב", "טו,", "טז)", "אף", "כי", "נתעב", "ונאלח", "איש", "שותה", "כמים", "עולה"]

abbrev speaker (variant : Bool) := if variant then «rabbah-bar-ulla» else «abaye»
abbrev description := (words.drop 6).take 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbah-bar-ulla» then decide ((words.drop 3).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 0).take 6 = ["(אמר)", "אביי", "ואיתימא", "רבה", "בר", "עולא"]) ∧
    ((speaker v = «rabbah-bar-ulla» ↔ v = true) ∧ (speaker v = «abaye» ↔ v = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 6).take 2 = ["נקרא", "נתעב"] ∧
     (words.drop 14).take 6 = ["נתעב", "ונאלח", "איש", "שותה", "כמים", "עולה"]) ∧
    (description = ["נקרא","נתעב"] ∧ words.count "נתעב" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlternativeSpeakersOnTheVerseFromJob
