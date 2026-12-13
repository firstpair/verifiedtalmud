import VerifiedTalmud.Catalog
/-! 101a:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.HunaDangerReading
open Catalog

def words : List String := ["אמר", "רב", "הונא", "(אין)", "הלכה", "כר'", "יוסי", "ואף", "רבי", "יוסי", "לא", "אמרה", "אלא", "משום", "סכנה", "כי", "הא", "דרב", "יצחק", "בר", "יוסף", "דאיבלע", "בארזא", "ואתעביד", "ליה", "ניסא", "פקע", "ארזא", "ופלטיה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["רב", "הונא"] else
  if p = «rabbi-yose-b-chalafta» then atWords ["רבי", "יוסי"] else
  []

theorem premise :
    witness «rav-huna» = [1] ∧
    witness «rabbi-yose-b-chalafta» = [8] ∧
    atWords ["(אין)", "הלכה"] = [3] ∧
    atWords ["לא", "אמרה", "אלא", "משום", "סכנה"] = [10] := by decide

theorem analysis :
    witness «rabbi-yose-b-chalafta» = [8] ∧
    atWords ["משום", "סכנה"] = [13] ∧
    atWords ["דרב", "יצחק", "בר", "יוסף"] = [17] ∧
    atWords ["ואתעביד", "ליה", "ניסא"] = [23] := by decide

end Talmud.HunaDangerReading
