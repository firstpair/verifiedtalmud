import VerifiedTalmud.Catalog
/-! 48a:5–7. Given leakage through either material, the strict test fails even if a minimal partition exists. The no-remedy reading remains a possible interpretation at this stage. In this discussion a minimal partition is sufficient despite leakage. A partition is still required. -/
namespace Talmud.WaterPassingThroughAnIronPartition
open Catalog

def paragraph5 : List String := ["אלא", "משום", "דקתני", "צריך", "מחיצה", "של", "ברזל", "להפסיקו", "ומאי", "שנא", "קנים", "דלא", "דעיילי", "בהו", "מיא", "של", "ברזל", "נמי", "עיילי", "בהו", "מיא"]
def paragraph6 : List String := ["ודילמא", "צריך", "ואין", "לו", "תקנה", "קאמר"]
def paragraph7 : List String := ["אלא", "משום", "דקל", "הוא", "שהקילו", "חכמים", "במים"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev divides141 (minimal leaks lenient : Bool) := minimal && (lenient || !leaks)

theorem textualCase (m : Bool) :
    ((words.drop 10).take 5 = ["קנים", "דלא", "דעיילי", "בהו", "מיא"] ∧
     (words.drop 15).take 6 = ["של", "ברזל", "נמי", "עיילי", "בהו", "מיא"] ∧
     (words.drop 22).take 4 = ["צריך", "ואין", "לו", "תקנה"]) ∧
    (divides141 m true false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 27).take 7 = ["אלא", "משום", "דקל", "הוא", "שהקילו", "חכמים", "במים"]) ∧
    (divides141 m true true = m ∧ divides141 false false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WaterPassingThroughAnIronPartition
