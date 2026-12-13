import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 23a:9. Rav Sheshet distinguishes a temporary site at entry but requires four cubits on departure once used.
MODEL: Model minimum distances for removing and replacing tefillin. Measure whole cubits for the stated transition only.
-/
namespace Talmud.TemporarySiteTransition
open Catalog

def test (v : Person) (fixed : Prop) (before after : Nat) := v=«rav-sheshet» ∧ (fixed → 4≤before) ∧ 4≤after

theorem criterion (a b : Nat) :
    test «rav-sheshet» False a b ∧ ¬test «rav-sheshet» True a b ↔ a<4 ∧ 4≤b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    test «rav-sheshet» False a b ∧ test «rav-sheshet» False b a ↔ test «rav-sheshet» True a b := by
  simp [test] at * <;> grind

end Talmud.TemporarySiteTransition
