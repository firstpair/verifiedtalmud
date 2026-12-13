import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 52a:6-7. The objection to the inference from the incident reported alongside Rabbi Yehuda’s account of retraction.
MODEL: For the two readings of the shaving requirement consider a spine and a skull from a single source. The rebuttal reads the case as lacking each, which is stronger than absence of a pair.
-/
namespace Talmud.OssuaryInferenceLimit
open Catalog

def test (v : Person) (e s c : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((e ∧ (s ∨ c) ∨ ¬e ∧ s ∧ c))

theorem criterion (s c : Prop) :
    ¬test «rabbi-yehudah-b-ilai» True s c ∧ ¬test «rabbi-yehudah-b-ilai» False s c ↔ ¬s ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (s c : Prop) :
    (test «rabbi-yehudah-b-ilai» True s c ↔ test «rabbi-yehudah-b-ilai» False s c) ↔ (s ↔ c) := by
  simp [test] at * <;> grind

end Talmud.OssuaryInferenceLimit
