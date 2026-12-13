import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 54b:10-12. Rabbi Elazar son of Rabbi Yose reports his father’s ten dried figs against ninety fresh. The discussion allows estimation.
MODEL: Scale only the reported counts. This makes no claim that fresh and dried volumes coincide.
-/
namespace Talmud.DriedFigRatio
open Catalog

def test (v : Person) (lots dried fresh : Nat) := v=«rabbi-yose-b-chalafta» ∧ dried=10*lots ∧ fresh=90*lots

theorem criterion (l d f : Nat) (h : test «rabbi-yose-b-chalafta» l d f) :
    10*d=d+f ∧ f=9*d := by
  simp [test] at * <;> grind

theorem boundary (l d f x y : Nat) (h : test «rabbi-yose-b-chalafta» l d f) (k : test «rabbi-yose-b-chalafta» l x y) :
    d+x+f+y=200*l ∧ 10*(d+x)=d+x+f+y := by
  simp [test] at * <;> grind

end Talmud.DriedFigRatio
