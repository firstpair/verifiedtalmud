import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 49b:12-15. Rabbi Yose the Galilean relates blessing to crowd size while Rabbi Akiva cites a uniform synagogue formula.
MODEL: Compare elaboration above the ten-person form at the listed hundred, thousand and ten-thousand thresholds. Ignore the leader’s grammatical choice.
-/
namespace Talmud.GraduatedZimmun
open Catalog

def test (v : Person) (n d : Nat) := 10≤n ∧ (v=«rabbi-akiva» ∧ d=0 ∨ v=«rabbi-yose-hagelili» ∧ (d=0 ∧ n<100 ∨ d=1 ∧ 100≤n ∧ n<1000 ∨ d=2 ∧ 1000≤n ∧ n<10000 ∨ d=3 ∧ 10000≤n))

theorem criterion (n d : Nat) (q : test «rabbi-yose-hagelili» n d) :
    test «rabbi-akiva» n d ↔ n<100 := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

theorem boundary (n d m e : Nat) (q : test «rabbi-yose-hagelili» n d) (k : test «rabbi-yose-hagelili» m e) (h : d<e) :
    n<m ∧ d≤2 := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

end Talmud.GraduatedZimmun
