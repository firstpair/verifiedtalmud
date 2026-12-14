import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 102a:23. Rav bars acquisition while the mother remains and the answer links the courtyard to personal capacity.
MODEL: Assume the courtyard holds the eggs from arrival onward and that removal of the obstacle restores capacity at a second time.
-/
namespace Talmud.CourtyardNestSequence
open Catalog

def test (v : Person) (a r t : Nat) := v=«rav» ∧ (a≤t ∧ r≤t)

theorem criterion (a r t : Nat) :
    test «rav» a r t ↔ max a r≤t := by
  simp [test] at * <;> grind

theorem boundary (a r t x : Nat) (q : test «rav» a r t) :
    ¬test «rav» a (r+x) t ↔ t-r<x := by
  simp [test] at * <;> grind

end Talmud.CourtyardNestSequence
