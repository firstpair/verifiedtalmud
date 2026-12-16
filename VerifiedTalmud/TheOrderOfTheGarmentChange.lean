import VerifiedTalmud.Catalog
/-! 25a:3. Rav Naḥman’s proposed reading puts the new garment on first. Represent the old garment as present until removal and the new one from donning onward. At any instant neither garment is present exactly when the ordinary garment has already been removed and the sacred trousers have yet to be donned. -/
namespace Talmud.TheOrderOfTheGarmentChange
open Catalog

def words : List String := ["ואידך", "הא", "ל\"ק", "הכי", "קתני", "עד", "שעודן", "עליהן", "בגדי", "חול", "מלבישין", "אותן", "מכנסי", "קדש", "והיו", "מפשיטין", "אותן", "בגדי", "חול", "ולא", "היו", "מניחין", "אלא", "מכנסים", "בלבד"]

abbrev covered334 (putOn remove time : Nat) := time < remove ∨ putOn ≤ time

theorem textualCase (p r t : Nat) :
    ((words.drop 5).take 9 = ["עד", "שעודן", "עליהן", "בגדי", "חול", "מלבישין", "אותן", "מכנסי", "קדש"]) ∧
    (p < r → covered334 p r t) := by
  refine ⟨by decide, ?_⟩
  unfold covered334
  omega

theorem consequence (p r t : Nat) :
    ((words.drop 14).take 5 = ["והיו", "מפשיטין", "אותן", "בגדי", "חול"] ∧
     (words.drop 22).take 3 = ["אלא", "מכנסים", "בלבד"]) ∧
    (¬ covered334 p r t ↔ r ≤ t ∧ t < p) := by
  refine ⟨by decide, ?_⟩
  unfold covered334
  omega

end Talmud.TheOrderOfTheGarmentChange
