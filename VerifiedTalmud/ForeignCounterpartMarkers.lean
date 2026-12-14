import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 2:1:2. Rabbi Abun distinguishes the obligation list from the imported varieties needing marks.
MODEL: Represent a genuine foreign counterpart by presence abroad without a distinguishing feature. Interpret the named counterexamples as different varieties.
-/
namespace Talmud.ForeignCounterpartMarkers
open Catalog

def test (v : Person) (f d : Prop) := v=«rabbi-abun-jerusalem» ∧ (¬(f ∧ ¬d))

theorem criterion (f d : Prop) (h : test «rabbi-abun-jerusalem» f d) :
    (¬test «rabbi-abun-jerusalem» f False ↔ f) ∧ (¬d → ¬f) := by
  simp [test] at * <;> grind

theorem boundary (f d g h : Prop) :
    test «rabbi-abun-jerusalem» (f ∨ g) (d ∧ h) → test «rabbi-abun-jerusalem» f d ∧ test «rabbi-abun-jerusalem» g h := by
  simp [test] at * <;> grind

end Talmud.ForeignCounterpartMarkers
