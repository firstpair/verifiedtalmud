import VerifiedTalmud.Catalog
/-! 32a:8–9. A monetary case may conclude the same day either way; a capital case concludes the same day for acquittal and the next day for conviction. The first flag marks a capital case, the second a case of impurity or purity. Monetary and purity cases begin from the greatest judge; capital cases from the side. -/
namespace Talmud.CapitalVerdictNextDayAndTheSide
open Catalog

def paragraph8 : List String := ["דיני", "ממונות", "גומרין", "בו", "ביום", "בין", "לזכות", "בין", "לחובה", "דיני", "נפשות", "גומרין", "בו", "ביום", "לזכות", "וביום", "שלאחריו", "לחובה", "לפיכך", "אין", "דנין", "לא", "בערב", "שבת", "ולא", "בערב", "יום", "טוב"]
def paragraph9 : List String := ["דיני", "ממונות", "הטמאות", "והטהרות", "מתחילין", "מן", "הגדול", "דיני", "נפשות", "מתחילין", "מן", "הצד"]

def words : List String := paragraph8 ++ paragraph9
abbrev verdictDays (capital acquit : Bool) : Nat := if capital && !acquit then 2 else 1
abbrev fromGreatest (capital purityCase : Bool) : Bool := !capital || purityCase

theorem textualCase  :
    ((words.drop 9).take 9 = ["דיני", "נפשות", "גומרין", "בו", "ביום", "לזכות", "וביום", "שלאחריו", "לחובה"]) ∧
    (verdictDays true false = 2 ∧ verdictDays true true = 1 ∧ verdictDays false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 35).take 5 = ["דיני", "נפשות", "מתחילין", "מן", "הצד"]) ∧
    (fromGreatest false p = true ∧ fromGreatest true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CapitalVerdictNextDayAndTheSide
