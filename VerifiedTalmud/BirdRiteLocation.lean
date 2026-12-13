import VerifiedTalmud.Catalog
/-! 63b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BirdRiteLocation
open Catalog

def words : List String := ["בכל", "מקום", "היתה", "כשירה", "[וכו']:", "מאי", "קאמר", "אמר", "רב", "אשי", "ה\"ק", "בכל", "מקום", "היתה", "כשירה", "למליקתה", "אלא", "זה", "היה", "מקומה", "להזאתה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  []

theorem anywhere :
    witness «rav-ashi» = [8] ∧
    atWords ["בכל", "מקום", "היתה", "כשירה"] = [0, 11] ∧
    atWords ["כשירה", "למליקתה"] = [14] := by decide

theorem corner :
    witness «rav-ashi» = [8] ∧
    atWords ["למליקתה"] = [15] ∧
    atWords ["אלא", "זה", "היה", "מקומה", "להזאתה"] = [16] := by decide

end Talmud.BirdRiteLocation
