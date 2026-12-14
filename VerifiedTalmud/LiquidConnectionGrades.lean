import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 105b:10-12. Rabbi Zeira asks whether the liquid connection supports counting successive grades.
MODEL: Assume two subthreshold portions linked solely by liquid. Light aggregation may cross its supplied minimum, but severe transmission requires one sufficient portion. Leave the recipient’s identity open.
-/
namespace Talmud.LiquidConnectionGrades
open Catalog

def test (v : Person) (a b l h : Nat) := v=«rav-zera» ∧ ((l≤a+b ∧ a<h ∧ b<h))

theorem criterion (a b l h : Nat) (q : test «rav-zera» a b l h) :
    l<2*h ∧ a+b<2*h := by
  simp [test] at * <;> grind

theorem boundary (a b l h x : Nat) (q : test «rav-zera» a b l h) :
    test «rav-zera» (a+x) b l h ↔ x<h-a := by
  simp [test] at * <;> grind

end Talmud.LiquidConnectionGrades
