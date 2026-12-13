import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 70a:1-3. Abaye’s comparison to ordinary grain is narrowed by the reply distinguishing enduring seed.
MODEL: Compare conditional bases for a second tithe once additional growth is included. Old material can be added only where it survives. No resolution asserted.
-/
namespace Talmud.PersistentSeedRetithing
open Catalog

def test (v : Person) (s k : Prop) (o b n : Nat) := v=«abaye» ∧ ((k → s) ∧ (k → n=o+b) ∧ (¬k → n=b))

theorem criterion (s : Prop) (o b n : Nat) :
    test «abaye» s True o b n ∧ test «abaye» s False o b n ↔ s ∧ o=0 ∧ n=b := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (o b n : Nat) (h : test «abaye» s True o b n ∨ test «abaye» s False o b n) :
    b<n ↔ s ∧ 0<o ∧ test «abaye» s True o b n := by
  simp [test] at * <;> grind

end Talmud.PersistentSeedRetithing
