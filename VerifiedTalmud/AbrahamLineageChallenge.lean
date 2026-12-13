import VerifiedTalmud.Catalog
/-! 100b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AbrahamLineageChallenge
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "פפא", "אלא", "מעתה", "גבי", "אברהם", "דכתיב", "(בראשית", "יז,", "ז)", "להיות", "לך", "לאלהים", "ולזרעך", "אחריך", "התם", "מאי", "קא", "מזהר", "ליה", "רחמנא", "הכי", "קאמר", "ליה", "לא", "תנסב", "עובדת", "כוכבים", "ושפחה", "דלא", "ליזיל", "זרעך", "בתרה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  if p = «abraham» then atWords ["אברהם"] else
  []

theorem premise :
    witness «rav-pappa» = [2] ∧
    witness «abraham» = [7] ∧
    atWords ["אלא", "מעתה", "גבי", "אברהם"] = [4] ∧
    atWords ["להיות", "לך", "לאלהים", "ולזרעך", "אחריך"] = [12] := by decide

theorem analysis :
    witness «rav-pappa» = [2] ∧
    witness «abraham» = [7] ∧
    atWords ["מאי", "קא", "מזהר", "ליה", "רחמנא"] = [18] ∧
    atWords ["דלא", "ליזיל", "זרעך", "בתרה"] = [31] := by decide

end Talmud.AbrahamLineageChallenge
