import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:1:9. The counterexample following Rabbi Yannai’s repeated half-portion distinguishes quantity handled from simultaneous presence.
MODEL: For two deposits let a be the first amount, b the second, and d the amount of the first lost before the second lands. Test only the common quantity requirement k.
-/
namespace Talmud.HalfFigOverlap
open Catalog

def test (v : Person) (a b d k : Nat) := v=«rabbi-yannai» ∧ (d≤a ∧ k≤a-d+b)

theorem criterion (a b d k : Nat) (q : d≤a) (h : k≤a+b) :
    ¬test «rabbi-yannai» a b d k ↔ a+b-k<d := by
  simp [test] at * <;> omega

theorem boundary (a d : Nat) (q : d≤a) :
    test «rabbi-yannai» a a d (2*a) ↔ d=0 := by
  simp [test] at * <;> omega

end Talmud.HalfFigOverlap
