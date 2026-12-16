import VerifiedTalmud.Catalog
/-! 48b:1. The question at the end of 48a distinguishes five effects on others from the following judgment on the participants themselves. Index the five from zero and place the closing application immediately after them. In the six positions of this exposition, the closing application alone lies outside the preceding five. This reconstructs the order of interpretation, without assuming the verses occur in that order in Isaiah. -/
namespace Talmud.TheClosingVerseAfterFiveEffects
open Catalog

def words : List String := ["הרחיבה", "שאול", "נפשה", "ופערה", "פיה", "לבלי", "חק", "וירד", "הדרה", "והמונה", "ושאונה", "ועלז", "בה"]

abbrev subjects906 (effects : Nat) (i : Nat) := i < effects
abbrev closing906 (effects : Nat) (i : Nat) := i = effects

theorem textualCase (i : Nat) :
    ((words.drop 0).take 7 = ["הרחיבה", "שאול", "נפשה", "ופערה", "פיה", "לבלי", "חק"]) ∧
    (subjects906 5 i → ¬ closing906 5 i) := by
  refine ⟨by decide, ?_⟩
  unfold subjects906 closing906
  omega

theorem consequence (i : Nat) :
    ((words.drop 7).take 6 = ["וירד", "הדרה", "והמונה", "ושאונה", "ועלז", "בה"]) ∧
    (i < 6 → (¬ subjects906 5 i ↔ closing906 5 i)) := by
  refine ⟨by decide, ?_⟩
  unfold subjects906 closing906
  omega

end Talmud.TheClosingVerseAfterFiveEffects
