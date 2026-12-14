import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 2b:2-3. The discussion proposes a model from the gate with fifteen cubits of hangings on each side.
MODEL: Compute only the geometric premise. The objection concerns applying the qualified term to an ordinary entrance.
-/
namespace Talmud.CourtyardOpeningResidual
open Catalog

def test (l w r : Nat) := l+w+r=50 ∧ 15≤l ∧ 15≤r

theorem criterion (l w r : Nat) (q : test l w r) :
    w≤20 ∧ (w=20 ↔ l=15 ∧ r=15) := by
  simp [test] at * <;> grind

theorem boundary (l w r : Nat) (q : test l w r) :
    20-w=(l-15)+(r-15) := by
  simp [test] at * <;> grind

end Talmud.CourtyardOpeningResidual
