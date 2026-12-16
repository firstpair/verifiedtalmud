import VerifiedTalmud.Catalog
/-! 16a:12–13. Compare failure to perform when required with actively making performance impossible. Exclude the inconsistent assignment that the same obligation was both fulfilled and nullified. Fix nonperformance. The first criterion then applies automatically, while the second still requires evidence of nullification. The question asks how to establish that additional fact. -/
namespace Talmud.NonperformanceAndActiveNullification
open Catalog

def paragraph12 : List String := ["הניחא", "למאן", "דתני", "קיימו", "ולא", "קיימו"]
def paragraph13 : List String := ["אלא", "למאן", "דתני", "ביטלו", "ולא", "ביטלו", "בשלמא", "גבי", "שילוח", "הקן", "משכחת", "לה", "אלא", "אונס", "ביטלו", "ולא", "ביטלו", "היכי", "משכחת", "לה"]

def words : List String := paragraph12 ++ paragraph13
abbrev tests176 (fulfilled nullified : Bool) := (!fulfilled, nullified)

theorem textualCase (f n : Bool) :
    ((words.drop 0).take 6 = ["הניחא", "למאן", "דתני", "קיימו", "ולא", "קיימו"] ∧
     (words.drop 6).take 6 = ["אלא", "למאן", "דתני", "ביטלו", "ולא", "ביטלו"]) ∧
    (¬ (f = true ∧ n = true) → ((tests176 f n).1 ≠ (tests176 f n).2 ↔ f = false ∧ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence (n : Bool) :
    ((words.drop 12).take 6 = ["בשלמא", "גבי", "שילוח", "הקן", "משכחת", "לה"] ∧
     (words.drop 20).take 6 = ["ביטלו", "ולא", "ביטלו", "היכי", "משכחת", "לה"]) ∧
    (tests176 false n = (true,n) ∧ (tests176 false n = (true,true) ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NonperformanceAndActiveNullification
