import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 28b:16. Rabbi Elazar ben Azarya invokes Zedekiah’s single cited merit as the lesser case in a consolation argument.
MODEL: Use a monotone threshold t for the honor at issue, comparing one cited deed to n qualifying merits. Numerical merit counts are a reconstruction of the inference and not a judgment of anyone’s life.
-/
namespace Talmud.ZedekiahHonorComparison
open Catalog

def test (v w : Person) (t n : Nat) := v=«rabbi-elazar-b-azaryah» ∧ w=«zedekiah» ∧ (t≤1 ∧ t≤n)

theorem criterion (t n : Nat) (h : t≤1) (q : 1≤n) :
    test «rabbi-elazar-b-azaryah» «zedekiah» t n ∧ test «rabbi-elazar-b-azaryah» «zedekiah» t (n+1) := by
  simp [test,«rabbi-elazar-b-azaryah»,«zedekiah»] at * <;> omega

theorem boundary (t n : Nat) (h : t≤1) :
    ¬test «rabbi-elazar-b-azaryah» «zedekiah» t n ↔ t=1 ∧ n=0 := by
  simp [test,«rabbi-elazar-b-azaryah»,«zedekiah»] at * <;> omega

end Talmud.ZedekiahHonorComparison
