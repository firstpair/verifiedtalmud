import VerifiedTalmud.Catalog
/-! 4a:1. Use upper and lower for eligible contributing pieces after treating the upper units as separated. The required count is left as a parameter. Natural subtraction makes the shortfall zero if the upper contribution already suffices. -/
namespace Talmud.CountingTheLowerFigCircles
open Catalog

def words : List String := ["אומר", "רואין", "את", "העליונות", "כאילו", "הן", "פרודות", "והתחתונות", "מעלות", "את", "העליונות"]

abbrev enough76 (required upper lower : Nat) := required ≤ upper + lower

theorem textualCase (r u l : Nat) :
    ((words.drop 1).take 10 = ["רואין", "את", "העליונות", "כאילו", "הן", "פרודות", "והתחתונות", "מעלות", "את", "העליונות"]) ∧
    ((¬ enough76 r u 0 ∧ enough76 r u l) ↔ u < r ∧ r ≤ u + l) := by
  refine ⟨by decide, ?_⟩
  unfold enough76
  omega

theorem consequence (r u l : Nat) :
    ((words.drop 7).take 4 = ["והתחתונות", "מעלות", "את", "העליונות"]) ∧
    (enough76 r u l ↔ r - u ≤ l) := by
  refine ⟨by decide, ?_⟩
  unfold enough76
  omega

end Talmud.CountingTheLowerFigCircles
