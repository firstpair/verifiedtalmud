import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 101a:11. Rabbi Yehuda requires five where the first teaching requires three able to prompt the text.
MODEL: Count available qualified people after removing those unable to prompt. Assume the competence requirement common to both and compare capacity to convene a panel.
-/
namespace Talmud.QualifiedReciters
open Catalog

def test (v : Person) (n u : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (u≤n ∧ 5≤n-u)

theorem criterion (n u : Nat) (q : u≤n) :
    3≤n-u ∧ ¬test «rabbi-yehudah-b-ilai» n u ↔ n=u+3 ∨ n=u+4 := by
  simp [test] at * <;> grind

theorem boundary (n u k : Nat) (h : test «rabbi-yehudah-b-ilai» n u) :
    test «rabbi-yehudah-b-ilai» n (u+k) ↔ k≤n-u-5 := by
  simp [test] at * <;> grind

end Talmud.QualifiedReciters
