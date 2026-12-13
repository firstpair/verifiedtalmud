import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 55a:5. Abaye distinguishes the broad term alalta from Rav Yosef’s five-species comparison.
MODEL: Count grain and additional undisputed proceeds in dinars against the thirteen thousand legacy. Exclude depreciating assets and later refinements.
-/
namespace Talmud.CropLegacyShortfall
open Catalog

def test (v : Person) (g x : Nat) := v=«abaye» ∧ 13000≤g+x ∨ v=«rav-yosef-b-chiyya» ∧ 13000≤g

theorem criterion (g x : Nat) :
    test «abaye» g x ∧ ¬test «rav-yosef-b-chiyya» g x ↔ g<13000 ∧ 13000-g≤x := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (g x k : Nat) (h : k≤x) :
    (test «abaye» (g+k) (x-k) ↔ test «abaye» g x) ∧ (test «rav-yosef-b-chiyya» (g+k) (x-k) ↔ 13000≤g+k) := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.CropLegacyShortfall
