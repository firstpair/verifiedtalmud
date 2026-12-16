import VerifiedTalmud.Catalog
/-! 78b:16. Treat ten handbreadths as the threshold for the separating stack in the cited Mishnah. Below it the model records only the absence of this barrier. Formalize the challenge by allowing the filling predicate to vary independently. A further premise connecting the two uses would be needed. -/
namespace Talmud.HayAsAFillingAndAsADivider
open Catalog

def words : List String := ["גמ׳", "ותבן", "לא", "חייץ", "והא", "אנן", "תנן", "מתבן", "שבין", "שתי", "חצירות", "גבוה", "עשרה", "טפחים", "מערבין", "שנים", "ואין", "מערבין", "אחד"]

abbrev separate600 (height : Nat) := 10 ≤ height
abbrev combined600 (height : Nat) := ¬ separate600 height

theorem textualCase (h : Nat) :
    ((words.drop 7).take 12 = ["מתבן", "שבין", "שתי", "חצירות", "גבוה", "עשרה", "טפחים", "מערבין", "שנים", "ואין", "מערבין", "אחד"]) ∧
    (h = 10 → separate600 h ∧ ¬ combined600 h) := by
  refine ⟨by decide, ?_⟩
  unfold combined600 separate600
  omega

theorem consequence  :
    ((words.drop 0).take 4 = ["גמ׳", "ותבן", "לא", "חייץ"]) ∧
    (∃ fills : Bool, separate600 10 ∧ fills = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨false, by decide, rfl⟩

end Talmud.HayAsAFillingAndAsADivider
