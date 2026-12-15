import VerifiedTalmud.Catalog
/-! 54a:21–22. Hold the paternal relationship fixed. Count only the two prohibitions at issue in the proposed reading of Yehudah. Compare with the cumulative reading when the marriage prohibition also applies. The passage raises an objection. -/
namespace Talmud.YehudahAndTheSecondGroundOfLiability
open Catalog

def paragraph21 : List String := ["ורבי", "יהודה", "ההוא", "מיבעי", "ליה", "משום", "אשת", "אב", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "אשת", "איש"]
def paragraph22 : List String := ["והאנן", "תנן", "הבא", "על", "אשת", "אב", "חייב", "עליה", "משום", "אשת", "אב", "ומשום", "אשת", "איש", "בין", "בחיי", "אביו", "בין", "לאחר", "מיתת", "אביו", "ולא", "פליג", "רבי", "יהודה"]

def words : List String := paragraph21 ++ paragraph22
abbrev grounds (excludeSecond married : Bool) : Nat := 1 + if married && !excludeSecond then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 11 = ["משום", "אשת", "אב", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "אשת", "איש"]) ∧
    (grounds true m = 1) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 8 = ["חייב", "עליה", "משום", "אשת", "אב", "ומשום", "אשת", "איש"]) ∧
    ((grounds true m ≠ grounds false m) ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.YehudahAndTheSecondGroundOfLiability
