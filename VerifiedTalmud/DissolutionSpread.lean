import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 25b:4. Rabbi Akiva extends dissolution of part to the entire vow in the Sabbath and Festival example.
MODEL: Use one vow over disjoint groups of days and a valid opening for the special days, not independent vows.
-/
namespace Talmud.DissolutionSpread
open Catalog

def test (v : Person) (special ordinary : Nat) := if v=«rabbi-akiva» ∧ special>0 then 0 else ordinary

theorem difference (s o : Nat) :
    test «rabbi-akiva» s o<o ↔ 0<s ∧ 0<o := by
  simp [test] at * <;> grind

theorem separation (s o : Nat) :
    test «rabbi-akiva» s o=test «rabbi-akiva» s 0+test «rabbi-akiva» 0 o ↔ s=0 ∨ o=0 := by
  simp [test] at * <;> grind

end Talmud.DissolutionSpread
