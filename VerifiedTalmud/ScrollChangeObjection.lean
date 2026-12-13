import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 41a:10-12. Rav Huna bar Yehuda’s concern about a scroll’s reputation faces Rabbi Yitzhak Nappaha’s three-scroll precedent.
MODEL: Compare a single reader with two scrolls to three with one each. Count changes forced by assigning each active reader a distinct first scroll. Do not infer a rule for all public readings.
-/
namespace Talmud.ScrollChangeObjection
open Catalog

def test (v : Person) (r s c : Nat) := ((v=«rav-huna-bar-yehuda» ∧ r=1 ∧ s=2) ∨ (v=«rabbi-yitzhak-nappaha» ∧ r=3 ∧ s=3)) ∧ r+c=s

theorem criterion (r s c : Nat) (h : test «rav-huna-bar-yehuda» r s c ∨ test «rabbi-yitzhak-nappaha» r s c) :
    0<c ↔ test «rav-huna-bar-yehuda» r s c := by
  simp [test,«rav-huna-bar-yehuda»,«rabbi-yitzhak-nappaha»] at * <;> grind

theorem boundary (r s c x y z : Nat) (h : test «rav-huna-bar-yehuda» r s c) (q : test «rabbi-yitzhak-nappaha» x y z) :
    s<y ∧ c>z ∧ x-r=(y-s)+(c-z) := by
  simp [test,«rav-huna-bar-yehuda»,«rabbi-yitzhak-nappaha»] at * <;> grind

end Talmud.ScrollChangeObjection
