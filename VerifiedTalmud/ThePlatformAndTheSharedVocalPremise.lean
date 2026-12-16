import VerifiedTalmud.Catalog
/-! 51a:4–5. For either proposed status, test whether every admitted class qualifies and no counterexample is present. A single unqualified player defeats the inference from platform alone. In the absence of individual exceptions compare the eligibility of the admitted classes separately for lineage and tithes. This tests the inference without assigning a particular view. -/
namespace Talmud.ThePlatformAndTheSharedVocalPremise
open Catalog

def paragraph4 : List String := ["אלא", "דכולי", "עלמא", "עיקר", "שירה", "בפה", "ובהא", "קא", "מיפלגי", "דמר", "סבר", "הכי", "הוה", "מעשה", "ומר", "סבר", "הכי", "הוה", "מעשה"]
def paragraph5 : List String := ["למאי", "נפקא", "מינה", "למעלין", "מדוכן", "ליוחסין", "ולמעשר", "קא", "מיפלגי"]

def words : List String := paragraph4 ++ paragraph5
abbrev evidence111 (allQualified exceptionPresent : Bool) := allQualified && !exceptionPresent

theorem textualCase (q : Bool) :
    ((words.drop 1).take 5 = ["דכולי", "עלמא", "עיקר", "שירה", "בפה"] ∧
     (words.drop 9).take 10 = ["דמר", "סבר", "הכי", "הוה", "מעשה", "ומר", "סבר", "הכי", "הוה", "מעשה"] ∧
     (words.drop 22).take 4 = ["למעלין", "מדוכן", "ליוחסין", "ולמעשר"]) ∧
    (evidence111 q true = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (l t : Bool) :
    ((words.drop 22).take 6 = ["למעלין", "מדוכן", "ליוחסין", "ולמעשר", "קא", "מיפלגי"]) ∧
    (evidence111 l false ≠ evidence111 t false ↔ l ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

end Talmud.ThePlatformAndTheSharedVocalPremise
