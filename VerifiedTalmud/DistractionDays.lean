import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 30b:8. Rabbi Yoḥanan requires sprinklings on days three and seven after loss of attention.
MODEL: Use inclusive day numbers with the first day at offset zero.
-/
namespace Talmud.DistractionDays
open Catalog

def test (v : Person) (start early late : Nat) := v=«rabbi-yochanan-b-napacha» ∧ early=start+2 ∧ late=start+6

theorem spacing (s e l : Nat) (h : test «rabbi-yochanan-b-napacha» s e l) :
    l=e+4 ∧ e≥2 := by
  simp [test] at * <;> omega

theorem reconstruct (e l : Nat) :
    test «rabbi-yochanan-b-napacha» (e-2) e l ↔ 2≤e ∧ l=e+4 := by
  simp [test] at * <;> omega

end Talmud.DistractionDays
