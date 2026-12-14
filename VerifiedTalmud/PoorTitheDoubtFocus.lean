import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 17a:2-3. Abaye redirects the dispute over poor tithe from certainty to suspicion.
MODEL: Model corrective separation as required on known omission or on uncertainty coupled with suspicion. Treat the rival presumptions separately.
-/
namespace Talmud.PoorTitheDoubtFocus
open Catalog

def test (v : Person) (k s : Prop) := v=«abaye» ∧ (k ∨ s)

theorem criterion (k s : Prop) :
    test «abaye» k s ∧ ¬test «abaye» k (¬s) ↔ ¬k ∧ s := by
  simp [test] at * <;> grind

theorem boundary (k s : Prop) :
    (test «abaye» False s ↔ test «abaye» k s) ↔ s ∨ ¬k := by
  simp [test] at * <;> grind

end Talmud.PoorTitheDoubtFocus
