import VerifiedTalmud.Catalog
/-! 132a:12. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ThreeSharedTerms
open Catalog

def words : List String := ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "דנין", "אות", "ברית", "ודורות", "מאות", "ברית", "ודורות", "לאפוקי", "הנך", "דחד", "חד", "הוא", "דכתיב", "בהן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-nahman-b-yitzhak» then atWords ["רב", "נחמן", "בר", "יצחק"] else
  []

theorem triple :
    witness «rav-nahman-b-yitzhak» = [2] ∧
    atWords ["אות", "ברית", "ודורות"] = [7] ∧
    atWords ["מאות", "ברית", "ודורות"] = [10] := by decide

theorem exclusion :
    witness «rav-nahman-b-yitzhak» = [2] ∧
    atWords ["ברית", "ודורות"] = [8, 11] ∧
    atWords ["לאפוקי", "הנך", "דחד", "חד", "הוא", "דכתיב", "בהן"] = [13] := by decide

end Talmud.ThreeSharedTerms
