import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 137a:20-23. The calendar cases run from the eighth to the twelfth day, with illness considered separately.
MODEL: For the listed calendar patterns use an uncertainty day, then an intervening Sabbath, then up to two festival days. Exclude illness.
-/
namespace Talmud.TwilightCalendarOffsets
open Catalog

def test (u s f d : Nat) := u≤1 ∧ s≤u ∧ f≤2*s ∧ d=8+u+s+f

theorem criterion (u s f d : Nat) (q : test u s f d) :
    8≤d ∧ d≤12 ∧ (d=12 ↔ f=2) := by
  simp [test] at * <;> grind

theorem boundary (u s f d : Nat) (q : test u s f d) :
    (u=1 ↔ 9≤d) ∧ (s=1 ↔ 10≤d) ∧ f=d-10 := by
  simp [test] at * <;> grind

end Talmud.TwilightCalendarOffsets
