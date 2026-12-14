import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 2a:12-14. Rava answers Abaye’s iron-wall objection by distinguishing temporary feasibility from actual construction.
MODEL: Use whole cubits and restrict to otherwise qualified dwellings. Contrast the twenty-cubit cutoff with a test demanding actual temporary construction.
-/
namespace Talmud.IronWallCapability
open Catalog

def test (v : Person) (h : Nat) := v=«rava» ∧ (h≤20)

theorem criterion (t : Prop) (h : Nat) :
    (test «rava» h ↔ t) ↔ ((t ∧ h≤20) ∨ (¬t ∧ 20<h)) := by
  simp [test] at * <;> grind

theorem boundary (h k : Nat) (q : test «rava» h) :
    ¬test «rava» (h+k) ↔ 20-h<k := by
  simp [test] at * <;> grind

end Talmud.IronWallCapability
