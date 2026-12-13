import VerifiedTalmud.Catalog
/-! 16a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MinorEyeBlemish
open Catalog

def words : List String := ["והשוחטן", "בחוץ", "פטור:", "רב", "הונא", "מתני", "חייב", "ומוקים", "לה", "בדוקין", "שבעין", "ואליבא", "דר\"ע", "דאמר", "אם", "עלו", "לא", "ירדו:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["רב", "הונא"] else
  if p = «rabbi-akiva» then atWords ["דר\"ע"] else
  []

theorem premise :
    witness «rav-huna» = [3] ∧
    atWords ["פטור:"] = [2] ∧
    atWords ["מתני", "חייב", "ומוקים", "לה", "בדוקין", "שבעין"] = [5] := by decide

theorem analysis :
    witness «rav-huna» = [3] ∧
    witness «rabbi-akiva» = [12] ∧
    atWords ["ואליבא", "דר\"ע"] = [11] ∧
    atWords ["אם", "עלו", "לא", "ירדו:"] = [14] := by decide

end Talmud.MinorEyeBlemish
