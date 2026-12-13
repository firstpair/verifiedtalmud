import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52a:5. Rabbi Yehuda contrasts a later sign with the first two-hair marker for refusal.
MODEL: Represent only the abstract dates of the two markers and test earlier versus later cutoffs.
-/
namespace Talmud.RefusalTimingRange
open Catalog

def test (v : Person) (a b t : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (a≤b ∧ t<b)

theorem criterion (a b t : Nat) :
    test «rabbi-yehudah-b-ilai» a b t ∧ a≤t ↔ a≤t ∧ t<b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    test «rabbi-yehudah-b-ilai» a b a ↔ a<b := by
  simp [test] at * <;> grind

end Talmud.RefusalTimingRange
