import VerifiedTalmud.Catalog
/-! 82b:6. In the two-basket context assign teruma to teruma and ordinary produce to ordinary produce. Count only new teruma entering the ordinary basket. For any positive amount the two assignments have different consequences even when the original stock equals the incoming amount. This models the proposed presumption alone. -/
namespace Talmud.TheMatchingBasketsInTheAlternativeAnswer
open Catalog

def words : List String := ["ואיבעית", "אימא", "שאני", "הכא", "דאיכא", "למימר", "שאני", "אומר"]

abbrev mixed126 (matched : Bool) (added : Nat) := if matched then 0 else added

theorem textualCase (n : Nat) :
    ((words.drop 0).take 4 = ["ואיבעית", "אימא", "שאני", "הכא"]) ∧
    (mixed126 true n = 0) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    ((words.drop 4).take 4 = ["דאיכא", "למימר", "שאני", "אומר"]) ∧
    (0 < n → mixed126 true n < n ∧ mixed126 false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [mixed126]

end Talmud.TheMatchingBasketsInTheAlternativeAnswer
