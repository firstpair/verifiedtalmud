import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 5b:1-2. The verses cited by Abaye and Rava distinguish the court ruling from action by the assembly.
MODEL: Combine the two citations. Given a ruling, x of n participating laypeople must form a strict majority. Court participation is not an extra condition. Compare the rejected minority and joint-participation readings.
-/
namespace Talmud.AssemblyMajorityVerses
open Catalog

def test (v w : Person) (r : Prop) (x n : Nat) := v=«abaye» ∧ w=«rava» ∧ (r ∧ x≤n ∧ n<2*x)

theorem criterion (r c : Prop) (x n : Nat) :
    test «abaye» «rava» r x n ∧ ¬(r ∧ n<2*x ∧ c) ↔ test «abaye» «rava» r x n ∧ ¬c := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (x n : Nat) (q : x≤n) (f : ¬test «abaye» «rava» True x n) (t : test «abaye» «rava» True (x+1) n) :
    n=2*x ∨ n=2*x+1 := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.AssemblyMajorityVerses
