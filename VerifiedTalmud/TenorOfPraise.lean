import VerifiedTalmud.Catalog
/-! 13a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TenorOfPraise
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "אמרה", "ר'", "עקיבא", "אלא", "לחדד", "בה", "התלמידים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  if p = «rabbi-akiva» then atWords ["ר'", "עקיבא"] else
  []

theorem chain :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    witness «shmuel-(amora)» = [4] ∧
    witness «rabbi-akiva» = [7] ∧
    atWords ["אמר"] = [0, 3] ∧
    atWords ["לא", "אמרה"] = [5] := by decide

theorem purpose :
    witness «shmuel-(amora)» = [4] ∧
    witness «rabbi-akiva» = [7] ∧
    atWords ["לא", "אמרה"] = [5] ∧
    atWords ["אלא", "לחדד", "בה", "התלמידים"] = [9] := by decide

end Talmud.TenorOfPraise
