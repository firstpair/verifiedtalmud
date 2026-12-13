import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:9:4. The seventy-year sleep narrative places destruction and rebuilding within the interval.
MODEL: Keep the two namesakes unresolved. Use ordered year coordinates for sleep, destruction, rebuilding and waking. No identification of a historical date or of which Honi is meant.
-/
namespace Talmud.SeventyYearSleepSpan
open Catalog

def test (s d r t : Nat) := s≤d ∧ d≤r ∧ r≤t ∧ t=s+70

theorem criterion (s d r t : Nat) (h : test s d r t) :
    (d-s)+(r-d)+(t-r)=70 ∧ r-d≤70 := by
  simp [test] at * <;> omega

theorem boundary (s d r t : Nat) (h : test s d r t) :
    r-d=70 ↔ s=d ∧ r=t := by
  simp [test] at * <;> omega

end Talmud.SeventyYearSleepSpan
