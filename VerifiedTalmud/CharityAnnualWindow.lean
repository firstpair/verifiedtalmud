import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 5:4:5. Rabbi Hiyya bar Ada reports elders accepting gifts before the Great Fast and declining thereafter.
MODEL: Restrict to the interval from New Year up to the fast and later dates in the same year. Leave festival endpoints out of the illustration.
-/
namespace Talmud.CharityAnnualWindow
open Catalog

def test (n f d : Nat) := n<d ∧ d<f

theorem criterion (n f d k : Nat) (q : test n f d) :
    ¬test n f (d+k) ↔ f-d≤k := by
  simp [test] at * <;> grind

theorem boundary (n f d : Nat) (q : test n f d) :
    ¬test n f (d+1) ∧ ¬test n f (d-1) ↔ f=n+2 := by
  simp [test] at * <;> grind

end Talmud.CharityAnnualWindow
