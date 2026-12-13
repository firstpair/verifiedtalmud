import VerifiedTalmud.Catalog
/-! 114b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoTribesMaternalClaim
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "משום", "רבי", "יהודה", "בן", "ר'", "שמעון", "דבר", "תורה", "האב", "יורש", "את", "בנו", "ואשה", "יורשת", "את", "בנה", "שנאמר", "מטות", "מקיש", "מטה", "האם", "למטה", "האב", "מה", "מטה", "האב", "אב", "יורש", "את", "בנו", "אף", "מטה", "האם", "אשה", "יורשת", "את", "בנה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["אמר", "רבי", "יוחנן"] else
  if p = «rabbi-yehuda-b-rabbi-shimon» then atWords ["רבי", "יהודה", "בן", "ר'", "שמעון"] else
  []

theorem premise :
    witness «rabbi-yochanan-b-napacha» = [0] ∧
    witness «rabbi-yehuda-b-rabbi-shimon» = [4] ∧
    atWords ["משום", "רבי", "יהודה", "בן", "ר'", "שמעון"] = [3] ∧
    atWords ["ואשה", "יורשת", "את", "בנה"] = [15] := by decide

theorem analysis :
    witness «rabbi-yochanan-b-napacha» = [0] ∧
    witness «rabbi-yehuda-b-rabbi-shimon» = [4] ∧
    atWords ["מקיש", "מטה", "האם", "למטה", "האב"] = [21] ∧
    atWords ["מה", "מטה", "האב", "אב", "יורש", "את", "בנו", "אף", "מטה", "האם", "אשה", "יורשת", "את", "בנה"] = [26] := by decide

end Talmud.TwoTribesMaternalClaim
