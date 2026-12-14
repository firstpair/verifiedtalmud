import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 75b:8-11. Bar Kappara’s interpretation and the ensuing discussion distinguish required volume from waiting until sunset.
MODEL: Model immediate effectiveness with the purification term and forty seah with the water phrase. Without the latter test the proposed positive-volume reading.
-/
namespace Talmud.ImmersionDualSources
open Catalog

def test (v : Person) (s p u : Prop) (x : Nat) := v=«bar-kappara» ∧ (0<x ∧ (p → 40≤x) ∧ (s ∨ u))

theorem criterion (s : Prop) (x : Nat) :
    test «bar-kappara» s False False x ∧ ¬test «bar-kappara» s True False x ↔ s ∧ 0<x ∧ x<40 := by
  simp [test] at * <;> grind

theorem boundary (w : Prop) (x : Nat) :
    test «bar-kappara» True True w x ∧ ¬test «bar-kappara» False True w x ↔ 40≤x ∧ ¬w := by
  simp [test] at * <;> grind

end Talmud.ImmersionDualSources
