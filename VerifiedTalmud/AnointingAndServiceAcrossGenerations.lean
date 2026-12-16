import VerifiedTalmud.Catalog
/-! 16b:8. Without the restrictive word the argument would require both anointing and service for later vessels. Service alone distinguishes that proposal from the conclusion. The original vessels are consecrated by anointing and later vessels through service. The comparison holds the two acts fixed. -/
namespace Talmud.AnointingAndServiceAcrossGenerations
open Catalog

def words : List String := ["אלא", "אותם", "למה", "לי", "אי", "לאו", "אותם", "הוה", "אמינא", "לדורות", "במשיחה", "ובעבודה", "דהא", "כתיב", "וכן", "תעשו", "כתב", "רחמנא", "אותם", "אותם", "במשיחה", "ולא", "לדורות", "במשיחה:"]

abbrev proposed807 (anointed used : Bool) := anointed && used
abbrev applies807 (original anointed used : Bool) := if original then anointed else used

theorem textualCase (a u : Bool) :
    ((words.drop 4).take 8 = ["אי", "לאו", "אותם", "הוה", "אמינא", "לדורות", "במשיחה", "ובעבודה"]) ∧
    (proposed807 a u ≠ applies807 false a u ↔ a = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

theorem consequence (a u : Bool) :
    ((words.drop 19).take 5 = ["אותם", "במשיחה", "ולא", "לדורות", "במשיחה:"]) ∧
    (applies807 true a u ≠ applies807 false a u ↔ a ≠ u) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

end Talmud.AnointingAndServiceAcrossGenerations
