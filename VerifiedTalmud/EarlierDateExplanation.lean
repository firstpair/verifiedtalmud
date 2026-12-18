import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 72a:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.EarlierDateExplanation
open Catalog

def words : List String := ["אמר", "ר'", "שמעון", "בן", "לקיש", "במחלוקת", "שנויה", "ור\"מ", "היא", "ורבי", "יוחנן", "אמר", "אפי'", "תימא", "רבנן", "גזירה", "שמא", "יגבה", "מזמן", "ראשון"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-shimon-b-lakish» then atWords ["שמעון", "בן", "לקיש"] else
  if p = «rabbi-meir» then atWords ["ור\"מ"] else
  if p = «rabbi-yochanan-b-napacha» then atWords ["ורבי", "יוחנן"] else
  []


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 5 = ["אמר", "ר'", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["ור\"מ", "היא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem premise :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    (witness «rabbi-shimon-b-lakish» = [2] ∧
    witness «rabbi-meir» = [7] ∧
    atWords ["במחלוקת", "שנויה"] = [5] ∧
    atWords ["ור\"מ", "היא"] = [7]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem analysis :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-meir» = true) ∧
    (witness «rabbi-yochanan-b-napacha» = [9] ∧
    atWords ["אפי'", "תימא", "רבנן"] = [12] ∧
    atWords ["גזירה", "שמא", "יגבה", "מזמן", "ראשון"] = [15]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EarlierDateExplanation
