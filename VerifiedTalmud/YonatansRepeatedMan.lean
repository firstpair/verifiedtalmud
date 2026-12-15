import VerifiedTalmud.Catalog
/-! 24a:15. The repeated term supplies an inclusion. Cases identify the husband in each example concerning his wife. The wife of a mentally incapacitated man is named. The paragraph breaks off after the next introductory word, so the list records only the two complete examples. -/
namespace Talmud.YonatansRepeatedMan
open Catalog

def words : List String := ["ורבי", "יונתן", "האי", "איש", "איש", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לרבות", "אשת", "חרש", "ואשת", "שוטה", "ואשת"]

inductive CaseKind where | deafMute | mentallyIncapacitated | unfinished deriving DecidableEq
abbrev included : List CaseKind := [.deafMute,.mentallyIncapacitated]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 0).take 2 = ["ורבי", "יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 2).take 6 = ["האי", "איש", "איש", "מאי", "עביד", "ליה"] ∧
     (words.drop 10).take 3 = ["לרבות", "אשת", "חרש"]) ∧
    (CaseKind.deafMute ∈ included) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 13).take 3 = ["ואשת", "שוטה", "ואשת"]) ∧
    (CaseKind.mentallyIncapacitated ∈ included ∧ included.length = 2 ∧ CaseKind.unfinished ∉ included) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YonatansRepeatedMan
