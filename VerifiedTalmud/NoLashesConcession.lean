import VerifiedTalmud.Catalog
/-! 7a:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.NoLashesConcession
open Catalog

def words : List String := ["מנודה", "אני", "לך", "וכו':", "אמר", "אביי", "מודה", "ר''ע", "לענין", "מלקות", "שאינו", "לוקה", "דאם", "כן", "ניתני", "ר'", "עקיבא", "מחמיר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  if p = «rabbi-akiva» then atWords ["עקיבא"] else
  []

theorem premise :
    witness «abaye» = [5] ∧
    witness «rabbi-akiva» = [16] ∧
    atWords ["מודה"] = [6] ∧
    atWords ["לענין", "מלקות", "שאינו", "לוקה"] = [8] := by decide

theorem analysis :
    witness «abaye» = [5] ∧
    witness «rabbi-akiva» = [16] ∧
    atWords ["דאם", "כן", "ניתני"] = [12] ∧
    atWords ["עקיבא", "מחמיר"] = [16] := by decide

end Talmud.NoLashesConcession
