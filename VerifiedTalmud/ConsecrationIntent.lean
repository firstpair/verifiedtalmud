import VerifiedTalmud.Catalog
/-! 17a:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ConsecrationIntent
open Catalog

def words : List String := ["אמר", "רבא", "אף", "אנן", "נמי", "תנינא", "זה", "הכלל", "כל", "הקומץ", "ונותן", "בכלי", "והמוליך", "והמקטיר", "לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פגול", "וחייבין", "עליו", "כרת"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem space :
    witness «rava» = [1] ∧
    atWords ["חוץ", "למקומו", "פסול"] = [22] ∧
    atWords ["ואין", "בו", "כרת"] = [25] := by decide

theorem time :
    witness «rava» = [1] ∧
    atWords ["כרת"] = [27, 33] ∧
    atWords ["חוץ", "לזמנו", "פגול"] = [28] ∧
    atWords ["וחייבין", "עליו", "כרת"] = [31] := by decide

end Talmud.ConsecrationIntent
