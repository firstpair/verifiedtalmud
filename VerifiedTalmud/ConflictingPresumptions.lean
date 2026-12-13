import VerifiedTalmud.Catalog
/-! 75b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ConflictingPresumptions
open Catalog

def words : List String := ["אמר", "רבא", "לא", "תימא", "רבי", "יהושע", "לא", "אזיל", "בתר", "חזקה", "דגופא", "כלל", "אלא", "כי", "לא", "אזיל", "ר'", "יהושע", "בתר", "חזקה", "דגופא", "היכא", "דאיכא", "חזקה", "דממונא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rabbi-yehoshua-b-hananyah» then atWords ["יהושע"] else
  []

theorem denial :
    witness «rava» = [1] ∧
    witness «rabbi-yehoshua-b-hananyah» = [5, 17] ∧
    atWords ["לא", "תימא"] = [2] ∧
    atWords ["חזקה", "דגופא"] = [9, 19] ∧
    atWords ["כלל"] = [11] := by decide

theorem condition :
    witness «rava» = [1] ∧
    witness «rabbi-yehoshua-b-hananyah» = [5, 17] ∧
    atWords ["חזקה", "דגופא"] = [9, 19] ∧
    atWords ["היכא", "דאיכא", "חזקה", "דממונא"] = [21] := by decide

end Talmud.ConflictingPresumptions
