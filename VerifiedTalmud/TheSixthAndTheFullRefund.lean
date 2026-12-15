import VerifiedTalmud.Catalog
/-! 95a:3. Measure the discrepancy against the value in common units. Cross multiplication avoids rounding at one sixth. Refund tracks the adjustment on a continuing sale. Exclude zero discrepancies. -/
namespace Talmud.TheSixthAndTheFullRefund
open Catalog

def words : List String := ["ת\"ש", "האונאה", "פחות", "משתות", "נקנה", "מקח", "יותר", "משתות", "בטל", "מקח", "שתות", "קנה", "ומחזיר", "אונאה"]

abbrev stands (value gap : Nat) := 6 * gap ≤ value
abbrev refund (value gap : Nat) := if 6 * gap = value then gap else 0

theorem textualCase (v g : Nat) :
    ((words.drop 2).take 8 = ["פחות", "משתות", "נקנה", "מקח", "יותר", "משתות", "בטל", "מקח"]) ∧
    (¬ stands v g ↔ v < 6*g) := by
  refine ⟨by decide, ?_⟩
  unfold stands; omega

theorem consequence (v g : Nat) :
    ((words.drop 10).take 4 = ["שתות", "קנה", "ומחזיר", "אונאה"]) ∧
    (0 < g → ((stands v g ∧ refund v g = g) ↔ v = 6*g)) := by
  refine ⟨by decide, ?_⟩
  unfold stands refund; split <;> omega

end Talmud.TheSixthAndTheFullRefund
