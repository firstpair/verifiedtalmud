import VerifiedTalmud.Catalog
/-! 69a:1. Measure gains in thirds of one total and losses in halves of another. Let g be one third of gains and l one half of losses. Compare alternative outcomes. For a gain measured in six equal units of size n, compare the recipient’s two thirds with one half. -/
namespace Talmud.HalfLossTwoThirdGain
open Catalog

def words : List String := ["אי", "פלגא", "בהפסד", "תרי", "תילתי", "באגר"]

theorem textualCase (g l : Nat) :
    ((words.drop 0).take 6 = ["אי", "פלגא", "בהפסד", "תרי", "תילתי", "באגר"]) ∧
    (2*g = l ↔ 4*(3*g) = 3*(2*l)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    ((words.drop 3).take 3 = ["תרי", "תילתי", "באגר"]) ∧
    ((6*n)/3*2 - (6*n)/2 = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfLossTwoThirdGain
