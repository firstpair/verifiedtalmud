import VerifiedTalmud.Catalog
/-! 61a:16. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ThreeDeclarations
open Catalog

def words : List String := ["הדר", "אמר", "רב", "יוסף", "לאו", "מילתא", "היא", "דאמרי", "דאפילו", "לר'", "יהודה", "בדיבורא", "נמי", "חיובי", "מחייב", "(דתנן)", "רבי", "יהודה", "אומר", "לעולם", "אינו", "חייב", "עד", "שיאמר", "אעבוד", "אלך", "ואעבוד", "נלך", "ונעבוד"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yosef-b-chiyya» then atWords ["רב", "יוסף"] else
  if p = «rabbi-yehudah-b-ilai» then atWords ["יהודה"] else
  []

theorem withdrawal :
    witness «rav-yosef-b-chiyya» = [2] ∧
    witness «rabbi-yehudah-b-ilai» = [10, 17] ∧
    atWords ["לאו", "מילתא", "היא", "דאמרי"] = [4] ∧
    atWords ["בדיבורא", "נמי", "חיובי", "מחייב"] = [11] := by decide

theorem utterances :
    witness «rav-yosef-b-chiyya» = [2] ∧
    witness «rabbi-yehudah-b-ilai» = [10, 17] ∧
    atWords ["עד", "שיאמר"] = [22] ∧
    atWords ["אעבוד"] = [24] ∧
    atWords ["אלך", "ואעבוד"] = [25] ∧
    atWords ["נלך", "ונעבוד"] = [27] := by decide

end Talmud.ThreeDeclarations
