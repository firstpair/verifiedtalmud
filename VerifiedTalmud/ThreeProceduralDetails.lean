import VerifiedTalmud.Catalog
/-! 56b:17. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ThreeProceduralDetails
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "נצרכה", "אלא", "לעדה", "ועדים", "והתראה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-nachman-b-yaakov» then atWords ["רב", "נחמן"] else
  if p = «rabbah-b-avuha» then atWords ["רבה", "בר", "אבוה"] else
  []

theorem transmission :
    witness «rav-nachman-b-yaakov» = [1] ∧
    witness «rabbah-b-avuha» = [4] ∧
    atWords ["אמר"] = [0, 3] ∧
    atWords ["אמר", "רבה", "בר", "אבוה"] = [3] := by decide

theorem restriction :
    witness «rav-nachman-b-yaakov» = [1] ∧
    witness «rabbah-b-avuha» = [4] ∧
    atWords ["לא", "נצרכה", "אלא"] = [7] ∧
    atWords ["לעדה", "ועדים", "והתראה"] = [10] := by decide

end Talmud.ThreeProceduralDetails
