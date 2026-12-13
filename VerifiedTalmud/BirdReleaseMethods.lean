import VerifiedTalmud.Catalog
/-! 141b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BirdReleaseMethods
open Catalog

def words : List String := ["עד", "כמה", "משלחה", "אמר", "רב", "יהודה", "כדי", "שתצא", "מתחת", "ידו", "במה", "משלחה", "רב", "הונא", "אמר", "ברגליה", "רב", "יהודה", "אמר", "באגפיה", "רב", "הונא", "אמר", "ברגליה", "דכתיב", "(ישעיהו", "לב,", "כ)", "משלחי", "רגל", "השור", "והחמור", "רב", "יהודה", "אמר", "באגפיה", "דהא", "כנפיה", "נינהו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  if p = «rav-huna» then atWords ["רב", "הונא"] else
  []

theorem premise :
    witness «rav-yehudah-b-yechezkel» = [4, 16, 32] ∧
    atWords ["עד", "כמה", "משלחה"] = [0] ∧
    atWords ["כדי", "שתצא", "מתחת", "ידו"] = [6] ∧
    atWords ["במה", "משלחה"] = [10] := by decide

theorem analysis :
    witness «rav-huna» = [12, 20] ∧
    witness «rav-yehudah-b-yechezkel» = [4, 16, 32] ∧
    atWords ["רב", "הונא", "אמר", "ברגליה"] = [12, 20] ∧
    atWords ["רב", "יהודה", "אמר", "באגפיה"] = [16, 32] := by decide

end Talmud.BirdReleaseMethods
