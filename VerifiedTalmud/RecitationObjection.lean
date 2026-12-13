import VerifiedTalmud.Catalog
/-! 12a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RecitationObjection
open Catalog

def words : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "אף", "בגבולין", "בקשו", "לקרות", "כן", "אלא", "שכבר", "בטלום", "מפני", "תרעומת", "המינין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["יהודה"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem proposal :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    witness «shmuel-(amora)» = [3] ∧
    atWords ["אף", "בגבולין", "בקשו", "לקרות", "כן"] = [4] := by decide

theorem objection :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    witness «shmuel-(amora)» = [3] ∧
    atWords ["שכבר", "בטלום"] = [10] ∧
    atWords ["מפני", "תרעומת", "המינין"] = [12] := by decide

end Talmud.RecitationObjection
