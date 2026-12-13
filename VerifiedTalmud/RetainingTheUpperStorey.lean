import VerifiedTalmud.Catalog
/-! 64a:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RetainingTheUpperStorey
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "תא", "שמע", "דאמר", "ריש", "לקיש", "זאת", "אומרת", "המוכר", "בית", "לחבירו", "ואמר", "לו", "על", "מנת", "שדיוטא", "העליונה", "שלי", "דיוטא", "העליונה", "שלו", "ואמרינן", "למאי", "הלכתא", "רב", "זביד", "אמר", "שאם", "רצה", "להוציא", "בה", "זיזין", "מוציא", "רב", "פפא", "אמר", "שאם", "רצה", "לבנות", "עלייה", "על", "גבה", "בונה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «ravina-(i)» then atWords ["רבינא"] else
  if p = «rav-ashi» then atWords ["לרב", "אשי"] else
  if p = «rabbi-shimon-b-lakish» then atWords ["ריש", "לקיש"] else
  if p = «rav-zevid» then atWords ["רב", "זביד"] else
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem premise :
    witness «ravina-(i)» = [1] ∧
    witness «rav-ashi» = [2] ∧
    witness «rabbi-shimon-b-lakish» = [7] ∧
    atWords ["על", "מנת", "שדיוטא", "העליונה", "שלי"] = [16] ∧
    atWords ["דיוטא", "העליונה", "שלו"] = [21] := by decide

theorem analysis :
    witness «rav-zevid» = [27] ∧
    witness «rav-pappa» = [36] ∧
    atWords ["להוציא", "בה", "זיזין", "מוציא"] = [32] ∧
    atWords ["לבנות", "עלייה", "על", "גבה", "בונה"] = [41] := by decide

end Talmud.RetainingTheUpperStorey
