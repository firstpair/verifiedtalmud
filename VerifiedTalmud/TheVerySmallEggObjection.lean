import VerifiedTalmud.Catalog
/-! 80a:4. Model the quantity contained in both candidates as their minimum. Every shared lower bound lies at or below the chicken egg if the other egg is larger. Allow a third candidate below the chicken egg. The very same rule now selects the tiny egg, so the rule alone cannot fix the desired measure. -/
namespace Talmud.TheVerySmallEggObjection
open Catalog

def words : List String := ["ואימא", "ביצת", "בר", "יוכני", "תפסת", "מרובה", "לא", "תפסת", "תפסת", "מועט", "תפסת", "ואימא", "ביעתא", "דציפורתא", "דזוטר", "טובא"]

abbrev common973 (a b : Nat) := min a b

theorem textualCase (c g x : Nat) :
    ((words.drop 0).take 4 = ["ואימא", "ביצת", "בר", "יוכני"] ∧
     (words.drop 4).take 7 = ["תפסת", "מרובה", "לא", "תפסת", "תפסת", "מועט", "תפסת"]) ∧
    (c < g → common973 c g = c ∧ (x ≤ c ∧ x ≤ g ↔ x ≤ c)) := by
  refine ⟨by decide, ?_⟩
  unfold common973
  omega

theorem consequence (s c g : Nat) :
    ((words.drop 11).take 5 = ["ואימא", "ביעתא", "דציפורתא", "דזוטר", "טובא"]) ∧
    (s < c → c < g → common973 s (common973 c g) = s ∧ common973 s (common973 c g) < c) := by
  refine ⟨by decide, ?_⟩
  unfold common973
  omega

end Talmud.TheVerySmallEggObjection
