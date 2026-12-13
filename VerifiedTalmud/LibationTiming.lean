import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 44a:18. Rabbi Meir limits his piggul statement to libations brought with the offering, answering the delay objection.
MODEL: An accompanying presentation is simultaneous on a timeline fine enough to distinguish separate acts. Model the cited ten-day window as inclusive, without assuming every simultaneous act accompanies.
-/
namespace Talmud.LibationTiming
open Catalog

def test (v : Person) (sacrifice libation : Nat) (withIt : Prop) := v=«rabbi-meir» ∧ withIt ∧ sacrifice=libation

theorem criterion (s l : Nat) :
    (s≤l ∧ l≤s+10 ∧ ¬test «rabbi-meir» s l True) ↔ s<l ∧ l-s≤10 := by
  simp [test] at * <;> grind

theorem boundary (s w : Nat) (a : Prop) (h : test «rabbi-meir» s w a) :
    test «rabbi-meir» (s+1) (w+1) a ∧ ¬test «rabbi-meir» s (w+1) a := by
  simp [test] at * <;> grind

end Talmud.LibationTiming
