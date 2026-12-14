import VerifiedTalmud.Catalog
/-! 36b:2. Ten. The flag of oxCourt marks that the case of the ox follows capital procedure. None, except that it is judged by twenty-three, as in capital cases. -/
namespace Talmud.TenDifferencesAndTheOx
open Catalog

def words : List String := ["א\"ר", "אבהו", "עשרה", "דברים", "יש", "בין", "דיני", "ממונות", "לדיני", "נפשות", "וכולן", "אין", "נוהגין", "בשור", "הנסקל", "חוץ", "מעשרים", "ושלשה"]

abbrev differences : Nat := 10
abbrev oxCourt (followsCapital : Bool) : Nat := if followsCapital then 23 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 8 = ["עשרה", "דברים", "יש", "בין", "דיני", "ממונות", "לדיני", "נפשות"]) ∧
    (differences = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 15).take 3 = ["חוץ", "מעשרים", "ושלשה"]) ∧
    (oxCourt true = 23 ∧ oxCourt false < oxCourt true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenDifferencesAndTheOx
