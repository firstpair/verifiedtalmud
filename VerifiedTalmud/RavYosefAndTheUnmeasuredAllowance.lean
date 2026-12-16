import VerifiedTalmud.Catalog
/-! 82b:16. The report continues on 83a. Separate knowing that a clearance suffices for the ox and equipment from knowing the least sufficient width. Use the four cubits supplied by the comparison on 83a as the minimum. This number is absent from the fragment itself. -/
namespace Talmud.RavYosefAndTheUnmeasuredAllowance
open Catalog

def words : List String := ["א\"ל", "אנא", "לא", "ידענא", "אלא", "עובדא", "הוה"]

abbrev fits484 (clearance required : Nat) := required ≤ clearance

theorem textualCase (c r : Nat) :
    ((words.drop 0).take 4 = ["א\"ל", "אנא", "לא", "ידענא"]) ∧
    (fits484 c r → fits484 (c+1) r ∧ c ≠ c+1) := by
  refine ⟨by decide, ?_⟩
  unfold fits484
  omega

theorem consequence (c : Nat) :
    ((words.drop 4).take 3 = ["אלא", "עובדא", "הוה"]) ∧
    (fits484 c 4 ∧ ¬ fits484 (c-1) 4 ↔ c = 4) := by
  refine ⟨by decide, ?_⟩
  unfold fits484
  omega

end Talmud.RavYosefAndTheUnmeasuredAllowance
