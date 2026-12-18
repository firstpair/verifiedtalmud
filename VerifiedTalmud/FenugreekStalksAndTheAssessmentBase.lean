import VerifiedTalmud.Catalog
/-! 13a:9. Compare quantities in common units. Equal taste motivates adding stalks to fruit in the rejected proposal. Under the stated exclusion, compare two harvests of equal total weight before rounding or applying any rate. -/
namespace Talmud.FenugreekStalksAndTheAssessmentBase
open Catalog

def words : List String := ["אלא", "תלתן", "אצטריכא", "ליה", "סד\"א", "הואיל", "וטעם", "עצו", "ופריו", "שוה", "לפרוש", "נמי", "אעצו", "קמ\"ל"]

abbrev base1994 (includeStalk : Bool) (fruit stalk : Nat) := if includeStalk then fruit+stalk else fruit

theorem textualCase (f s : Nat) :
    ((words.drop 5).take 8 = ["הואיל", "וטעם", "עצו", "ופריו", "שוה", "לפרוש", "נמי", "אעצו"]) ∧
    (base1994 true f s > base1994 false f s ↔ 0 < s) := by
  refine ⟨by decide, ?_⟩
  simp [base1994] <;> omega

theorem consequence (f s g t : Nat) :
    ((words.drop 10).take 4 = ["לפרוש", "נמי", "אעצו", "קמ\"ל"]) ∧
    (f+s = g+t → (base1994 false f s < base1994 false g t ↔ t < s)) := by
  refine ⟨by decide, ?_⟩
  simp [base1994] <;> omega

end Talmud.FenugreekStalksAndTheAssessmentBase
