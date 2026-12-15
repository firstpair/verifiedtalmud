import VerifiedTalmud.Catalog
/-! 86b:15–17. Penalty 0 is liability for humiliation, 1 exile, 2 lashes and 3 court-imposed death. Rabbi Yehuda exempts a blind person from all four. The flag marks Rabbi Yehuda’s view. Rabbi Meir reads seeing him not as including the blind, so a blind killer is exiled. -/
namespace Talmud.BlindPersonAndHumiliation
open Catalog

def paragraph15 : List String := ["המבייש", "את", "הסומא", "וכו':", "מתניתין", "דלא", "כר'", "יהודה", "דתניא", "ר'", "יהודה", "אומר", "סומא", "אין", "לו", "בושת", "וכך", "היה", "ר'", "יהודה", "פוטר", "מחייבי", "גליות", "ומחייבי", "מלקיות", "ומחייבי", "מיתות", "ב\"ד"]
def paragraph16 : List String := ["מ\"ט", "דר'", "יהודה", "גמר", "עיניך", "עיניך", "מעדים", "זוממין", "מה", "התם", "סומין", "לא", "אף", "הכא", "סומין", "לא"]
def paragraph17 : List String := ["מחייבי", "גליות", "דתניא", "(במדבר", "לה,", "כג)", "בלא", "ראות", "פרט", "לסומא", "דברי", "ר'", "יהודה", "ר'", "מאיר", "אומר", "לרבות", "את", "הסומא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev blindExempt (yehuda : Bool) (penalty : Nat) : Bool := yehuda && decide (penalty ≤ 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 57).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 6 = ["סומא", "אין", "לו", "בושת", "וכך", "היה"]) ∧
    (blindExempt true 0 = true ∧ blindExempt true 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 58).take 5 = ["מאיר", "אומר", "לרבות", "את", "הסומא"]) ∧
    (blindExempt false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlindPersonAndHumiliation
