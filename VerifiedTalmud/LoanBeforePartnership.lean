import VerifiedTalmud.Catalog
/-! 48b:16–17. Place the loan, the Sabbatical year and the partnership on one timeline. A true flag means the loan came before the Sabbatical year. The revision allows extension when the loan came after it. -/
namespace Talmud.LoanBeforePartnership
open Catalog

def paragraph16 : List String := ["ת\"ש", "לוה", "הימנו", "ערב", "שביעית", "ולמוצאי", "שביעית", "נעשה", "לו", "שותף", "או", "אריס", "אין", "מגלגלין", "טעמא", "דלוה", "הימנו", "ערב", "שביעית", "דאתיא", "שביעית", "אפקעתיה", "הא", "שאר", "שני", "שבוע", "מגלגלין"]
def paragraph17 : List String := ["לא", "תימא", "הא", "שאר", "שני", "שבוע", "מגלגלין", "אלא", "אימא", "נעשה", "לו", "שותף", "או", "אריס", "ערב", "שביעית", "ולמוצאי", "שביעית", "לוה", "הימנו", "מגלגלין"]

def words : List String := paragraph16 ++ paragraph17
abbrev roll (loanFirst : Bool) := !loanFirst

theorem textualCase (l y p : Nat) :
    ((words.drop 1).take 13 = ["לוה", "הימנו", "ערב", "שביעית", "ולמוצאי", "שביעית", "נעשה", "לו", "שותף", "או", "אריס", "אין", "מגלגלין"]) ∧
    (l < y → y < p → l < p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    ((words.drop 36).take 12 = ["נעשה", "לו", "שותף", "או", "אריס", "ערב", "שביעית", "ולמוצאי", "שביעית", "לוה", "הימנו", "מגלגלין"]) ∧
    (roll l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LoanBeforePartnership
