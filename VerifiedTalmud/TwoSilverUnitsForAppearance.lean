import VerifiedTalmud.Catalog
/-! 6a:8. Use silver maot as whole units and read the quoted valuation as a minimum. Truncated subtraction yields the least supplement even if the threshold has already been reached. -/
namespace Talmud.TwoSilverUnitsForAppearance
open Catalog

def words : List String := ["ב\"ש", "אומרים", "הראייה", "שתי", "כסף", "כו':"]

abbrev meets56 (value : Nat) := 2 ≤ value
abbrev shortage56 (value : Nat) := 2 - value

theorem textualCase (v : Nat) :
    ((words.drop 2).take 3 = ["הראייה", "שתי", "כסף"]) ∧
    (meets56 2 ∧ (meets56 v → 2 ≤ v)) := by
  refine ⟨by decide, ?_⟩
  unfold meets56
  omega

theorem consequence (v a : Nat) :
    ((words.drop 0).take 5 = ["ב\"ש", "אומרים", "הראייה", "שתי", "כסף"]) ∧
    (meets56 (v+a) ↔ shortage56 v ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold meets56 shortage56
  omega

end Talmud.TwoSilverUnitsForAppearance
