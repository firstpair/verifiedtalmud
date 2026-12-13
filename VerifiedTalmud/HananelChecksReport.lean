import VerifiedTalmud.Catalog
/-! 24b:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.HananelChecksReport
open Catalog

def words : List String := ["אמר", "להו", "זילו", "שיילוה", "לרב", "חננאל", "אי", "אמר", "הלכה", "כרבי", "יוסי", "בן", "המשולם", "איפשוט", "לכו", "אתו", "שיילוה", "אמר", "להו", "הכי", "אמר", "רב", "הלכה", "כרבי", "יוסי", "בן", "המשולם", "אתו", "לקמיה", "דרב", "הונא", "אמר", "להו", "כנגדו", "ביום", "טוב", "מותר", "איתמר", "נמי", "אמר", "רב", "חנניה", "בר", "שלמיא", "משמיה", "דרב", "כנגדו", "ביום", "טוב"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-chananel» then atWords ["לרב", "חננאל"] else
  if p = «rav-huna» then atWords ["דרב", "הונא"] else
  if p = «rav» then atWords ["אמר", "רב", "הלכה"] else
  if p = «rabbi-yose-b-hameshullam» then atWords ["כרבי", "יוסי", "בן", "המשולם"] else
  []

theorem premise :
    witness «rav-chananel» = [4] ∧
    witness «rav» = [20] ∧
    witness «rabbi-yose-b-hameshullam» = [9, 23] ∧
    atWords ["הלכה", "כרבי", "יוסי", "בן", "המשולם"] = [8, 22] ∧
    atWords ["הכי", "אמר", "רב"] = [19] := by decide

theorem analysis :
    witness «rav-huna» = [29] ∧
    witness «rav-chananel» = [4] ∧
    atWords ["אתו", "לקמיה", "דרב", "הונא"] = [27] ∧
    atWords ["כנגדו", "ביום", "טוב", "מותר"] = [33] := by decide

end Talmud.HananelChecksReport
