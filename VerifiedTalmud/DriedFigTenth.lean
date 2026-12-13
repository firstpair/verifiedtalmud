import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 2:2:4. Rabbi Yishmael son of Rabbi Yose reports his father taking ten dried figs for ninety fresh.
MODEL: Scale only the reported count example by positive whole batches b with d dried and f fresh. Do not resolve the competing volume conventions.
-/
namespace Talmud.DriedFigTenth
open Catalog

def test (v : Person) (b d f : Nat) := v=«rabbi-yishmael-b-yose» ∧ (0<b ∧ d=10*b ∧ f=90*b)

theorem criterion (b d f : Nat) (q : test «rabbi-yishmael-b-yose» b d f) :
    10*d=d+f ∧ 0<d := by
  simp [test] at * <;> grind

theorem boundary (b d f x y z : Nat) (q : test «rabbi-yishmael-b-yose» b d f) (k : test «rabbi-yishmael-b-yose» x y z) :
    test «rabbi-yishmael-b-yose» (b+x) (d+y) (f+z) ∧ (d+f=y+z → b=x) := by
  simp [test] at * <;> grind

end Talmud.DriedFigTenth
