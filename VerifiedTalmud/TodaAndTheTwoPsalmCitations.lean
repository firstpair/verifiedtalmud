import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:26. The name Toda is read against two different uses of the same word. Identify the defense citation by its psalm and verse and the judges’ answer by the reply flag. The reply uses the thanks-offering in Psalm 50. Compare the cited passages without endorsing the inference from wordplay. -/
namespace Talmud.TodaAndTheTwoPsalmCitations
open Catalog

def words : List String := ["אתיוהו", "לתודה", "אמר", "תודה", "יהרג", "הכתיב", "(תהלים", "ק,", "א)", "מזמור", "לתודה", "אמרו", "לו", "אין", "תודה", "יהרג", "דכתיב", "(שם", "נ,", "כג)", "זובח", "תודה", "יכבדנני"]

abbrev plea1589 (reply : Bool) := if reply then (50,23) else (100,1)
abbrev favorable1589 (p : Nat × Nat) := p = (100,1)

def inPassage (p : Person) : Bool :=
  if p = «toda-sanhedrin» then decide ((words.drop 0).take 2 = ["אתיוהו", "לתודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «toda-sanhedrin» = true ∧
     (words.drop 9).take 7 = ["מזמור", "לתודה", "אמרו", "לו", "אין", "תודה", "יהרג"]) ∧
    (favorable1589 (plea1589 r) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «toda-sanhedrin» = true ∧
     (words.drop 16).take 7 = ["דכתיב", "(שם", "נ,", "כג)", "זובח", "תודה", "יכבדנני"]) ∧
    (plea1589 true = (50,23) ∧ plea1589 true ≠ plea1589 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TodaAndTheTwoPsalmCitations
