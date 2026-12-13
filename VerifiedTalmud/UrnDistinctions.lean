import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 41b:2. Abaye contrasts a large addition to retained hot water with a small one and with an emptied urn.
MODEL: Large means the warming-only class described. No thermal or safety inference.
-/
namespace Talmud.UrnDistinctions
open Catalog

def test (v : Person) (retained large : Prop) := v=«abaye» ∧ retained ∧ large

theorem interventions (r l : Prop) :
    (test «abaye» True l ∧ ¬test «abaye» r l) ↔ l ∧ ¬r := by
  simp [test] at * <;> grind

theorem swaps (r l : Prop) :
    (test «abaye» (¬r) l ∨ test «abaye» r (¬l)) ↔ ¬(r ↔ l) := by
  simp [test] at * <;> grind

end Talmud.UrnDistinctions
