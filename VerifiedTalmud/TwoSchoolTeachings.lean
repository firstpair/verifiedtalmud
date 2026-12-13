import VerifiedTalmud.Catalog
/-! 37b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoSchoolTeachings
open Catalog

def words : List String := ["אמר", "אביי", "האי", "תנא", "דבי", "ר'", "ישמעאל", "מפיק", "מאידך", "תנא", "דבי", "ר'", "ישמעאל"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  if p = «rabbi-yishmael-b-elisha» then atWords ["ישמעאל"] else
  []

theorem school :
    witness «abaye» = [1] ∧
    witness «rabbi-yishmael-b-elisha» = [6, 12] ∧
    atWords ["תנא", "דבי", "ר'", "ישמעאל"] = [3, 9] := by decide

theorem contrast :
    witness «abaye» = [1] ∧
    witness «rabbi-yishmael-b-elisha» = [6, 12] ∧
    atWords ["האי", "תנא"] = [2] ∧
    atWords ["מפיק", "מאידך", "תנא"] = [7] := by decide

end Talmud.TwoSchoolTeachings
