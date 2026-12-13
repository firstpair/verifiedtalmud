import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 105a:15-17. The two versions distinguish a vessel requirement from a prohibition on bare ground and the ruling for final waters also excludes hot water.
MODEL: Restrict to the closing washing, cold water c and the disposition of water in a vessel v or off bare ground g. A vessel is off bare ground. A wood barrier can satisfy g without v.
-/
namespace Talmud.WashingTemperatureBounds
open Catalog

def test (s c v g : Prop) := c ∧ (v → g) ∧ ((s ∧ v) ∨ (¬s ∧ g))

theorem criterion (c v g : Prop) :
    (test False c v g ∧ ¬test True c v g) ↔ c ∧ ¬v ∧ g := by
  simp [test] at * <;> grind

theorem boundary (c v g : Prop) (q : test True c v g) :
    test False c v g ∧ ¬test False (¬c) v g ∧ ¬test True c (¬v) g := by
  simp [test] at * <;> grind

end Talmud.WashingTemperatureBounds
