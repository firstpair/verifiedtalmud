import VerifiedTalmud.Catalog
/-! 31a:8–9. The year is counted in hours (8760 in an illustrative common year). Rabbi derives the exact count from “a full year”. The first flag marks Rabbi’s view, the second the derivation from “until the end of the year of its sale”. That verse supplies the hour-to-hour count, leaving “full” to include the leap month. -/
namespace Talmud.RabbiCountsTheYearHourToHour
open Catalog

def paragraph8 : List String := ["ורבי", "מעת", "לעת", "מנא", "ליה", "נפקא", "ליה", "מתמימה", "ורבנן", "ההוא", "מיבעי", "ליה", "לעיבורה"]
def paragraph9 : List String := ["ורבי", "נמי", "הא", "מיבעי", "ליה", "לעיבורה", "הכי", "נמי", "מיום", "ליום", "ומעת", "לעת", "מעד", "תום", "שנת", "ממכרו", "נפקא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev yearComplete (hoursPassed : Nat) : Bool := decide (8760 ≤ hoursPassed)
abbrev includesLeapMonth (rabbiView fromFullYear : Bool) : Bool := rabbiView || fromFullYear

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["ורבי", "מעת", "לעת"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 3 = ["נפקא", "ליה", "מתמימה"]) ∧
    (yearComplete 8759 = false ∧ yearComplete 8760 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 19).take 11 = ["הכי", "נמי", "מיום", "ליום", "ומעת", "לעת", "מעד", "תום", "שנת", "ממכרו", "נפקא:"]) ∧
    (includesLeapMonth r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RabbiCountsTheYearHourToHour
