import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 84b:15. The first flag says the marriage is forbidden to the man, the second that the verb is repeated. The repetition teaches that the woman too is warned through the man. The derivation needs both the man’s prohibition and the repeated verb. -/
namespace Talmud.WomanWarnedThroughTheMan
open Catalog

def words : List String := ["מתיב", "רבין", "בר", "נחמן", "לא", "יקחו", "לא", "יקחו", "מלמד", "שהאשה", "מוזהרת", "על", "ידי", "האיש"]

abbrev womanWarned (prohibitedToMan repeatedVerb : Bool) : Bool := prohibitedToMan && repeatedVerb

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-nahman» then decide ((words.drop 1).take 3 = ["רבין", "בר", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «ravin-b-nahman» = true ∧
     (words.drop 0).take 8 = ["מתיב", "רבין", "בר", "נחמן", "לא", "יקחו", "לא", "יקחו"]) ∧
    (womanWarned true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «ravin-b-nahman» = true ∧
     (words.drop 8).take 6 = ["מלמד", "שהאשה", "מוזהרת", "על", "ידי", "האיש"]) ∧
    (womanWarned a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WomanWarnedThroughTheMan
