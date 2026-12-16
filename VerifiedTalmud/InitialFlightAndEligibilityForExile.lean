import VerifiedTalmud.Catalog
/-! 10b:12. The first coordinate records possible initial flight and the second eligibility for exile on the intent criterion alone. The accompanying explanation permits flight in either case. The reply and following baraita allow an intentional actor to flee initially. That case defeats the inference from arrival to entitlement. -/
namespace Talmud.InitialFlightAndEligibilityForExile
open Catalog

def words : List String := ["אמר", "מר", "בשגגה", "בא", "מעשה", "לידו", "פשיטא", "דאי", "במזיד", "בר", "גלות", "הוא", "אין"]

abbrev possible176 (intentional : Bool) := (true, !intentional)

theorem textualCase (i : Bool) :
    ((words.drop 2).take 4 = ["בשגגה", "בא", "מעשה", "לידו"] ∧
     (words.drop 7).take 5 = ["דאי", "במזיד", "בר", "גלות", "הוא"]) ∧
    ((possible176 i).2 = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    ((words.drop 6).take 7 = ["פשיטא", "דאי", "במזיד", "בר", "גלות", "הוא", "אין"]) ∧
    ((possible176 true).1 = true ∧ (possible176 true).2 = false ∧ (possible176 false).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InitialFlightAndEligibilityForExile
