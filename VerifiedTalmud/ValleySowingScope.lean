import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 46b:5-7. The Gemara contrasts labor upon the soil itself with an interpretation restricted to sowing.
MODEL: Treat sowing s as necessarily acting on the ground g. Compare the broad and narrow prohibitions only under this assumption.
-/
namespace Talmud.ValleySowingScope
open Catalog

def test (u s g : Prop) := s ∨ (u ∧ g)

theorem criterion (s g : Prop) :
    test True s g ∧ ¬test False s g ↔ g ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (s g : Prop) (h : s → g) :
    (¬test True s g ↔ ¬g) ∧ ((test True s g ↔ test False s g) ↔ (s ↔ g)) := by
  simp [test] at * <;> grind

end Talmud.ValleySowingScope
