import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62b:15. Rabbi Akiva accepts a commitment to study upon betrothal, then returns after twelve years of study.
MODEL: Assume betrothal precedes or coincides with departure, measuring dates in whole years and allowing an unspecified interval before leaving. The conditional promise itself fixes no departure date.
-/
namespace Talmud.AkivaStudyReturn
open Catalog

def test (v : Person) (b d r : Nat) := v=«rabbi-akiva» ∧ (b≤d ∧ r=d+12)

theorem criterion (b d r : Nat) (q : test «rabbi-akiva» b d r) :
    r-b=12+(d-b) ∧ (r=b+12 ↔ d=b) := by
  simp [test] at * <;> omega

theorem boundary (b r : Nat) :
    test «rabbi-akiva» b (r-12) r ↔ b+12≤r := by
  simp [test] at * <;> omega

end Talmud.AkivaStudyReturn
