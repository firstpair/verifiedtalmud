import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 68a:4-6. Abaye substitutes habituation for unusual processing in explaining the distinction between new grain and leaven.
MODEL: Compare only the candidate reasons for caution, before Rava’s challenge about the Rabbis.
-/
namespace Talmud.FamiliarityDecree
open Catalog

def test (v : Person) (unusual familiar : Prop) := (v=«abaye» ∧ familiar) ∨ (v≠«abaye» ∧ ¬unusual)

theorem separate (u f : Prop) :
    ¬u ∧ ¬test «abaye» u f ↔ ¬u ∧ ¬f := by
  simp [test] at * <;> grind

theorem independence (u w f : Prop) :
    (test «abaye» u f ↔ test «abaye» w f) ∧ ((test «abaye» u f ↔ ¬u) ↔ (f ↔ ¬u)) := by
  simp [test] at * <;> grind

end Talmud.FamiliarityDecree
