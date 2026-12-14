import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 59b:21. Rabbi Nehemiah excludes stains on objects incapable of receiving impurity.
MODEL: Use stone and attachment as sufficient reasons for nonsusceptibility in the bench examples. Model necessary conditions for stain effect, without reversing them.
-/
namespace Talmud.InsusceptibleStainSurface
open Catalog

def test (v : Person) (s a u e : Prop) := v=«rabbi-nehemiyah» ∧ (((s ∨ a) → ¬u) ∧ (e → u))

theorem criterion (s a u e : Prop) (h : test «rabbi-nehemiyah» s a u e) (q : e) :
    ¬s ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (s a u e : Prop) (h : test «rabbi-nehemiyah» s a u e) :
    test «rabbi-nehemiyah» s a (¬u) e ↔ ¬s ∧ ¬a ∧ ¬e := by
  simp [test] at * <;> grind

end Talmud.InsusceptibleStainSurface
