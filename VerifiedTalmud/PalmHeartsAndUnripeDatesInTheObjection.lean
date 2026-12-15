import VerifiedTalmud.Catalog
/-! 28b:6. In the cited baraita the first coordinate records purchase eligibility and the second susceptibility. The palm heart is a counterexample. Keep the eiruv question separate from the two properties reported in this citation. -/
namespace Talmud.PalmHeartsAndUnripeDatesInTheObjection
open Catalog

def words : List String := ["ובכפניות", "אין", "מערבין", "והתניא", "קור", "ניקח", "בכסף", "מעשר", "ואין", "מטמא", "טומאת", "אוכלין", "וכפניות", "נקחות", "בכסף", "מעשר", "ומטמאות", "טומאת", "אוכלים"]

inductive Produce57 where | heart | dates deriving DecidableEq
open Produce57
abbrev listed57 (x : Produce57) := (true,decide (x = dates))

theorem textualCase  :
    ((words.drop 4).take 8 = ["קור", "ניקח", "בכסף", "מעשר", "ואין", "מטמא", "טומאת", "אוכלין"]) ∧
    ((listed57 heart).1 = true ∧ (listed57 heart).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Produce57) :
    ((words.drop 12).take 7 = ["וכפניות", "נקחות", "בכסף", "מעשר", "ומטמאות", "טומאת", "אוכלים"]) ∧
    (listed57 p = (true,true) ↔ p = dates) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PalmHeartsAndUnripeDatesInTheObjection
