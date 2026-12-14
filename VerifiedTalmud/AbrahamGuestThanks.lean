import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 10b:1. Abraham redirects his guests’ gratitude from the host to the source of the meal.
MODEL: Reconstruct the argument as requiring thanks to a provider. Assign ultimate provision exclusively in the example. Do not interpret the absence of an obligation as a ban on thanking the host.
-/
namespace Talmud.AbrahamGuestThanks
open Catalog

def test (v : Person) (p g a h : Prop) := v=«abraham» ∧ ((p ↔ ¬g) ∧ (p → a) ∧ (g → h))

theorem criterion (p g a h : Prop) (q : test «abraham» p g a h) :
    a ∨ h := by
  simp [test] at * <;> grind

theorem boundary (a h : Prop) :
    test «abraham» True False a h ∧ test «abraham» False True a h ↔ a ∧ h := by
  simp [test] at * <;> grind

end Talmud.AbrahamGuestThanks
