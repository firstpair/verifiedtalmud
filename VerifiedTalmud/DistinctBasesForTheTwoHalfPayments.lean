import VerifiedTalmud.Catalog
/-! 42b:8. Measure payments in half units so the master receives the fine numeral and the heirs the ransom numeral. Keep the statutory fine fixed and vary the assessed ransom. -/
namespace Talmud.DistinctBasesForTheTwoHalfPayments
open Catalog

def words : List String := ["ת\"ש", "המית", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "נותן", "חצי", "קנס", "לרבו", "וחצי", "כופר", "ליורשיו", "מאי", "לאו", "כמשנה", "אחרונה"]

abbrev twicePaid (fine ransom : Nat) := fine + ransom

theorem textualCase (f r : Nat) :
    ((words.drop 8).take 7 = ["נותן", "חצי", "קנס", "לרבו", "וחצי", "כופר", "ליורשיו"]) ∧
    (twicePaid f r = 2*f ↔ r = f) := by
  refine ⟨by decide, ?_⟩
  unfold twicePaid; omega

theorem consequence (f r k : Nat) :
    ((words.drop 12).take 3 = ["וחצי", "כופר", "ליורשיו"]) ∧
    (twicePaid f (r+k) = twicePaid f r + k) := by
  refine ⟨by decide, ?_⟩
  unfold twicePaid; omega

end Talmud.DistinctBasesForTheTwoHalfPayments
