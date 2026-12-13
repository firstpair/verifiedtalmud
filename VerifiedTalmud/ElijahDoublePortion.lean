import VerifiedTalmud.Catalog
/-! 7b:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ElijahDoublePortion
open Catalog

def words : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "ודילמא", "לקיומי", "ביה", "ברכתא", "דאליהו", "דכתיב", "(מלכים", "ב", "ב,", "ט)", "ויהי", "נא", "פי", "שנים", "ברוחך", "אלי", "אמר", "ליה", "אי", "הכי", "היינו", "דתניא", "על", "רגליו", "עמד", "ולביתו", "לא", "הלך"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  if p = «abaye» then atWords ["לאביי"] else
  if p = «elijah» then atWords ["דאליהו"] else
  []

theorem alternative :
    witness «rav-pappa» = [2] ∧
    witness «abaye» = [4] ∧
    witness «elijah» = [9] ∧
    atWords ["ודילמא", "לקיומי", "ביה", "ברכתא"] = [5] ∧
    atWords ["פי", "שנים", "ברוחך", "אלי"] = [17] := by decide

theorem reply :
    witness «abaye» = [4] ∧
    witness «rav-pappa» = [2] ∧
    atWords ["אמר", "ליה"] = [0, 21] ∧
    atWords ["על", "רגליו", "עמד"] = [27] ∧
    atWords ["ולביתו", "לא", "הלך"] = [30] := by decide

end Talmud.ElijahDoublePortion
