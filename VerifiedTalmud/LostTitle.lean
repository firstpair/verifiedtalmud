import VerifiedTalmud.Catalog
/-! 44b:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.LostTitle
open Catalog

def words : List String := ["והאמר", "רב", "פפא", "אע\"ג", "דאמור", "רבנן", "המוכר", "שדה", "לחבירו", "שלא", "באחריות", "ובא", "בע\"ח", "וטרפה", "אינו", "חוזר", "עליו", "נמצאת", "שאינה", "שלו", "חוזר", "עליו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem creditor :
    witness «rav-pappa» = [1] ∧
    atWords ["שלא", "באחריות"] = [9] ∧
    atWords ["וטרפה", "אינו", "חוזר", "עליו"] = [13] := by decide

theorem ownership :
    witness «rav-pappa» = [1] ∧
    atWords ["חוזר", "עליו"] = [15, 20] ∧
    atWords ["נמצאת", "שאינה", "שלו", "חוזר", "עליו"] = [17] := by decide

end Talmud.LostTitle
