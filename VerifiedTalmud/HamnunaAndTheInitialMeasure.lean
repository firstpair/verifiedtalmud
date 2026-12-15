import VerifiedTalmud.Catalog
/-! 31a:6. Use Rav Hamnuna’s impurity comparison as expanded in the aligned edition. Assume no loss on division and leave his generation unspecified. Use two equal halves of a positive even measure to show why the sum alone cannot prove the required amount was present initially in either act. This is an arithmetic illustration. -/
namespace Talmud.HamnunaAndTheInitialMeasure
open Catalog

def words : List String := ["ורב", "המנונא", "אמר", "התם", "איכא", "שיעורא", "הכא", "ליכא", "שיעורא"]

abbrev initial (whole threshold : Nat) := threshold ≤ whole

theorem textualCase (total piece limit : Nat) :
    ((words.drop 0).take 6 = ["ורב", "המנונא", "אמר", "התם", "איכא", "שיעורא"]) ∧
    (initial total limit → piece ≤ total → initial (piece + (total - piece)) limit) := by
  refine ⟨by decide, ?_⟩
  unfold initial; omega

theorem consequence (n : Nat) :
    ((words.drop 6).take 3 = ["הכא", "ליכא", "שיעורא"]) ∧
    (0 < n → ¬ initial n (2*n) ∧ initial (n+n) (2*n)) := by
  refine ⟨by decide, ?_⟩
  unfold initial; omega

end Talmud.HamnunaAndTheInitialMeasure
