import VerifiedTalmud.Catalog
/-! 16a:1. The line completes Rabbi Yohanan’s statement on 15b. Model plowing and feeding on the resulting crop as events at the same time. The parable turns on simultaneity and gives no numerical measure of ordinary agricultural delay. -/
namespace Talmud.TheForetasteInJobsField
open Catalog

def words : List String := ["מעין", "העולם", "הבא"]

abbrev simultaneous528 (plowing feeding : Nat) := plowing = feeding

theorem textualCase (t d : Nat) :
    ((words.drop 0).take 3 = ["מעין", "העולם", "הבא"]) ∧
    (simultaneous528 t (t+d) ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold simultaneous528
  omega

theorem consequence (t d : Nat) :
    ((words.drop 0).take 3 = ["מעין", "העולם", "הבא"]) ∧
    (0 < d → ¬ simultaneous528 t (t+d)) := by
  refine ⟨by decide, ?_⟩
  unfold simultaneous528
  omega

end Talmud.TheForetasteInJobsField
