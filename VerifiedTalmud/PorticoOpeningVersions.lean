import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 94b:12-15. Rav and Samuel differ over a portico roof edge, with alternate reports about openings up to or above ten cubits.
MODEL: Use whole cubits and track carrying distances within the portico. The first version allows both throughout up to ten, the second limits both above ten. Hold all other conditions fixed.
-/
namespace Talmud.PorticoOpeningVersions
open Catalog

def test (v : Person) (b : Prop) (x d : Nat) := d≤4 ∨ (b ∧ (x≤10 ∨ v=«rav») ∨ ¬b ∧ x≤10 ∧ v=«rav»)

theorem criterion (x d : Nat) :
    test «rav» True x d ∧ ¬test «shmuel-(amora)» True x d ↔ 10<x ∧ 4<d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (x d : Nat) :
    test «rav» False x d ∧ ¬test «shmuel-(amora)» False x d ↔ x≤10 ∧ 4<d ∧ test «shmuel-(amora)» True x d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.PorticoOpeningVersions
