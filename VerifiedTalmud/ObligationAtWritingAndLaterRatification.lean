import VerifiedTalmud.Catalog
/-! 176a:5. Represent the undertaking made with planned witnessed delivery. The obligation under discussion begins at writing and not at an earlier date. For the handwritten debt the extra undertaking was absent at writing. Later ratification cannot change that original condition. This says nothing against the underlying debt. -/
namespace Talmud.ObligationAtWritingAndLaterRatification
open Catalog

def words : List String := ["שאני", "התם", "דמשעת", "כתיבה", "הוא", "דשעבד", "נפשיה:"]

abbrev attached494 (intended : Bool) (writing time : Nat) := intended = true ∧ writing ≤ time

theorem textualCase (w t : Nat) :
    ((words.drop 0).take 4 = ["שאני", "התם", "דמשעת", "כתיבה"]) ∧
    (attached494 true w w ∧ (t < w → ¬ attached494 true w t)) := by
  refine ⟨by decide, ?_⟩
  simp [attached494] <;> omega

theorem consequence (w r : Nat) :
    ((words.drop 4).take 3 = ["הוא", "דשעבד", "נפשיה:"]) ∧
    (w < r → attached494 true w r ∧ ¬ attached494 false w r) := by
  refine ⟨by decide, ?_⟩
  simp [attached494] <;> omega

end Talmud.ObligationAtWritingAndLaterRatification
