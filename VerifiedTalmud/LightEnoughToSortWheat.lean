import VerifiedTalmud.Catalog
import VerifiedTalmud.NoUnlitCourtyardInJerusalem
/-! 53a:1. The teaching continues 52b:17. Model visibility for sorting wheat by a positive threshold. It follows that the witness had light, with no numerical brightness assigned. A two-level counterexample separates the general illumination claim from the one reported instance of sorting. These numbers are illustrative only. -/
namespace Talmud.LightEnoughToSortWheat
open Catalog

def words : List String := ["אשה", "היתה", "בוררת", "חטים", "לאור", "של", "בית", "השואבה:"]

abbrev sort1743 (brightness need : Nat) := need ≤ brightness

theorem textualCase (b n : Nat) :
    ((words.drop 0).take 8 = ["אשה", "היתה", "בוררת", "חטים", "לאור", "של", "בית", "השואבה:"]) ∧
    (0 < n → sort1743 b n → 0 < b) := by
  refine ⟨by decide, ?_⟩
  unfold sort1743
  omega

theorem consequence  :
    ((words.drop 2).take 6 = ["בוררת", "חטים", "לאור", "של", "בית", "השואבה:"]) ∧
    (¬ Talmud.NoUnlitCourtyardInJerusalem.dark919 (fun _ => True) (fun i => 0 < i+1) ∧ sort1743 2 2 ∧ ¬ sort1743 1 2) := by
  refine ⟨by decide, ?_⟩
  simp [Talmud.NoUnlitCourtyardInJerusalem.dark919, sort1743]

end Talmud.LightEnoughToSortWheat
