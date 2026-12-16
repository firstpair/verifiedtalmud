import VerifiedTalmud.Catalog
/-! 46b:10. Use emergence of the forehead as the birth marker. The cited case places it strictly before conversion and assigns neither period. The same case also excludes a birth offering. Compare its timing premise with a hypothetical later birth marker, assuming completion follows emergence. -/
namespace Talmud.ForeheadEmergenceBeforeConversion
open Catalog

def words : List String := ["בכל", "מקום", "לאיתויי", "מאי", "לאיתויי", "הא", "דתנו", "רבנן", "גיורת", "שיצאה", "פדחת", "ולדה", "בהיותה", "נכרית", "ואח\"כ", "נתגיירה", "אין", "נותנין", "לה", "ימי", "טומאה", "וימי", "טהרה", "ואינה", "מביאה", "קרבן", "לידה"]

abbrev before113 (emergence conversion : Nat) := emergence < conversion

theorem textualCase (e c : Nat) :
    ((words.drop 9).take 7 = ["שיצאה", "פדחת", "ולדה", "בהיותה", "נכרית", "ואח\"כ", "נתגיירה"] ∧
     (words.drop 16).take 7 = ["אין", "נותנין", "לה", "ימי", "טומאה", "וימי", "טהרה"]) ∧
    (before113 e c ↔ e + 1 ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold before113
  omega

theorem consequence (e f c : Nat) :
    ((words.drop 0).take 4 = ["בכל", "מקום", "לאיתויי", "מאי"] ∧
     (words.drop 9).take 3 = ["שיצאה", "פדחת", "ולדה"] ∧
     (words.drop 23).take 4 = ["ואינה", "מביאה", "קרבן", "לידה"]) ∧
    (e ≤ f → ((before113 e c ∧ ¬ before113 f c) ↔ e < c ∧ c ≤ f)) := by
  refine ⟨by decide, ?_⟩
  unfold before113
  omega

end Talmud.ForeheadEmergenceBeforeConversion
