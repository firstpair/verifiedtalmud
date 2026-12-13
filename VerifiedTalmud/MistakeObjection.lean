import VerifiedTalmud.Catalog
/-! 13b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MistakeObjection
open Catalog

def words : List String := ["אי", "הכי", "קשיא", "רישא", "אמר", "אביי", "רישא", "משום", "דאיכא", "מקח", "טעות", "אמר", "ליה", "רבא", "רישא", "משום", "דאיכא", "מקח", "טעות", "סיפא", "ליכא", "מקח", "טעות"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  if p = «rava» then atWords ["רבא"] else
  []

theorem repeated :
    witness «abaye» = [5] ∧
    witness «rava» = [13] ∧
    atWords ["רישא", "משום", "דאיכא", "מקח", "טעות"] = [6, 14] := by decide

theorem lastClause :
    witness «abaye» = [5] ∧
    witness «rava» = [13] ∧
    atWords ["מקח", "טעות"] = [9, 17, 21] ∧
    atWords ["סיפא", "ליכא", "מקח", "טעות"] = [19] := by decide

end Talmud.MistakeObjection
