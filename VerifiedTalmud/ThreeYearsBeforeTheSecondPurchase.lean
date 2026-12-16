import VerifiedTalmud.Catalog
/-! 58b:3. Assume continuous enjoyment of the produce in the former owner’s presence. Time is counted in completed years and the sale follows that use. The baraita specifies presence of the former owner. Even a longer interval alone cannot instantiate this case. Later discussion examines the buyer’s claim separately. -/
namespace Talmud.ThreeYearsBeforeTheSecondPurchase
open Catalog

def words : List String := ["ת\"ר", "לקח", "מן", "הסיקריקון", "ואכלה", "שלש", "שנים", "בפני", "בעלים", "וחזר", "ומכרה", "לאחר", "אין", "לבעלים", "על", "לוקח", "שני", "כלום"]

abbrev facts170 (start sale : Nat) (present : Bool) := start+3 ≤ sale ∧ present = true

theorem textualCase (a t : Nat) :
    ((words.drop 1).take 11 = ["לקח", "מן", "הסיקריקון", "ואכלה", "שלש", "שנים", "בפני", "בעלים", "וחזר", "ומכרה", "לאחר"]) ∧
    ((¬ facts170 a t true ∧ facts170 a (t+1) true) ↔ t = a+2) := by
  refine ⟨by decide, ?_⟩
  simp [facts170]; omega

theorem consequence (a n : Nat) :
    ((words.drop 7).take 11 = ["בפני", "בעלים", "וחזר", "ומכרה", "לאחר", "אין", "לבעלים", "על", "לוקח", "שני", "כלום"]) ∧
    (facts170 a (a+3+n) true ∧ ¬ facts170 a (a+3+n) false) := by
  refine ⟨by decide, ?_⟩
  simp [facts170]

end Talmud.ThreeYearsBeforeTheSecondPurchase
