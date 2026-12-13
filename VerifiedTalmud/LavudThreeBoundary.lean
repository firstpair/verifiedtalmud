import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 97a:17-19. Rav Hisda and Rav Hamnuna exchange objections to explaining lavud by uneven surfaces or passage of goats.
MODEL: Use the final received rule of strictly less than three handbreadths, leaving the two speaker orders open. Model two independent gaps without merging them into a single joint.
-/
namespace Talmud.LavudThreeBoundary
open Catalog

def test (v : Person) (a b : Nat) := v=«rav-chisda» ∧ (a<3 ∧ b<3)

theorem criterion (a b : Nat) :
    test «rav-chisda» a b ↔ max a b≤2 := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) (q : test «rav-chisda» a b) :
    test «rav-chisda» (a+k) (b+k) ↔ k≤2-max a b := by
  simp [test] at * <;> grind

end Talmud.LavudThreeBoundary
