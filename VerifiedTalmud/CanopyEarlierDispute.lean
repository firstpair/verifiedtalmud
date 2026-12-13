import VerifiedTalmud.Catalog
/-! 57b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.CanopyEarlierDispute
open Catalog

def words : List String := ["אמר", "רמי", "בר", "חמא", "יש", "חופה", "לפסולות", "באנו", "למחלוקת", "רבי", "מאיר", "ורבי", "אלעזר", "ורבי", "שמעון"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rami-b-hama» then atWords ["רמי", "בר", "חמא"] else
  if p = «rabbi-meir» then atWords ["רבי", "מאיר"] else
  if p = «shimon-bar-yochai» then atWords ["ורבי", "שמעון"] else
  []

theorem premise :
    witness «rami-b-hama» = [1] ∧
    atWords ["יש", "חופה", "לפסולות"] = [4] ∧
    atWords ["באנו", "למחלוקת"] = [7] := by decide

theorem analysis :
    witness «rami-b-hama» = [1] ∧
    witness «rabbi-meir» = [9] ∧
    witness «shimon-bar-yochai» = [13] ∧
    atWords ["רבי", "מאיר", "ורבי", "אלעזר", "ורבי", "שמעון"] = [9] := by decide

end Talmud.CanopyEarlierDispute
