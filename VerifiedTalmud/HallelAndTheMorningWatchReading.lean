import VerifiedTalmud.Catalog
/-! 28a:4. Restrict the implication to the morning reading in the case introduced by this abbreviated citation. The continuation distinguishes sources of obligation. The opening implication alone leaves both possibilities when Hallel is absent. -/
namespace Talmud.HallelAndTheMorningWatchReading
open Catalog

def words : List String := ["כל", "יום", "שיש", "בו", "הלל", "אין", "בו", "מעמד", "כו':", "מה", "הפרש", "בין", "זה", "לזה", "הללו", "דברי", "תורה", "והללו", "דברי", "סופרים:"]

abbrev fits67 (hallel reading : Bool) := hallel = true → reading = false

theorem textualCase (h : Bool) :
    ((words.drop 0).take 8 = ["כל", "יום", "שיש", "בו", "הלל", "אין", "בו", "מעמד"]) ∧
    (fits67 h true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 9).take 11 = ["מה", "הפרש", "בין", "זה", "לזה", "הללו", "דברי", "תורה", "והללו", "דברי", "סופרים:"]) ∧
    (fits67 false false ∧ fits67 false true ∧ ¬ fits67 true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HallelAndTheMorningWatchReading
