import VerifiedTalmud.Catalog
/-! 6a:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.LivestockParticulars
open Catalog

def words : List String := ["אמר", "רב", "פפא", "(שמות", "לד,", "יט)", "כל", "מקנך", "תזכר", "כלל", "שור", "ושה", "וחמור", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "שור", "ושה", "וחמור", "אין", "מידי", "אחרינא", "לא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem items :
    witness «rav-pappa» = [1] ∧
    atWords ["שור", "ושה", "וחמור"] = [10, 21] := by decide

theorem restriction :
    witness «rav-pappa» = [1] ∧
    atWords ["כלל", "ופרט"] = [14] ∧
    atWords ["אין", "בכלל", "אלא", "מה", "שבפרט"] = [16] ∧
    atWords ["מידי", "אחרינא", "לא"] = [25] := by decide

end Talmud.LivestockParticulars
