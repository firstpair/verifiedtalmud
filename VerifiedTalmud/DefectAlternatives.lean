import VerifiedTalmud.Catalog
/-! 10a:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.DefectAlternatives
open Catalog

def words : List String := ["איתמר", "השוחט", "בסכין", "ונמצאת", "פגומה", "אמר", "רב", "הונא", "אפילו", "שיבר", "בה", "עצמות", "כל", "היום", "פסולה", "חיישינן", "שמא", "בעור", "נפגמה", "ורב", "חסדא", "אמר", "כשרה", "שמא", "בעצם", "נפגמה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["רב", "הונא"] else
  if p = «rav-chisda» then atWords ["ורב", "חסדא"] else
  []

theorem chronology :
    witness «rav-huna» = [6] ∧
    witness «rav-chisda» = [19] ∧
    atWords ["שמא"] = [16, 23] ∧
    atWords ["שמא", "בעור", "נפגמה"] = [16] ∧
    atWords ["שמא", "בעצם", "נפגמה"] = [23] := by decide

theorem results :
    witness «rav-huna» = [6] ∧
    witness «rav-chisda» = [19] ∧
    atWords ["שיבר", "בה", "עצמות"] = [9] ∧
    atWords ["פסולה"] = [14] ∧
    atWords ["כשרה"] = [22] := by decide

end Talmud.DefectAlternatives
