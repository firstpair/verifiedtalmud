import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 29a:11-14. Abba Shaul ben Botnit and his colleagues bring separate lots of three hundred jars for public use.
MODEL: Count jars without equating the values of oil and wine. Track separate amounts assigned and the combined remainder.
-/
namespace Talmud.PublicUseJars
open Catalog

def test (v : Person) (x y r : Nat) := v=«abba-shaul-b-botnit» ∧ (x≤300 ∧ y≤300 ∧ x+y+r=600)

theorem criterion (x y r : Nat) (q : test «abba-shaul-b-botnit» x y r) :
    (r=0 ↔ x=300 ∧ y=300) ∧ (r<300 → 0<x ∧ 0<y) := by
  simp [test] at * <;> grind

theorem boundary (x y r : Nat) (q : test «abba-shaul-b-botnit» x y r) :
    (x=y ↔ 2*x+r=600) ∧ (x<y → 2*x+r<600) := by
  simp [test] at * <;> grind

end Talmud.PublicUseJars
