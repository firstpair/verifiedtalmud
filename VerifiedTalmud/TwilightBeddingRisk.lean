import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 65a:14-15. Rabbi Natan allows for the husband arriving at twilight without his customary bedding.
MODEL: Let r apply the precaution against late arrival, a denote the wife’s custom, b the husband’s, and t a live twilight risk. Compare grounds to provide extra bedding.
-/
namespace Talmud.TwilightBeddingRisk
open Catalog

def test (v : Person) (r a b t : Prop) := v=«rabbi-natan-habavli» ∧ (a ∨ (r ∧ b ∧ t))

theorem criterion (a b t : Prop) :
    test «rabbi-natan-habavli» True a b t ∧ ¬test «rabbi-natan-habavli» False a b t ↔ ¬a ∧ b ∧ t := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-natan-habavli» True a b True ↔ test «rabbi-natan-habavli» True a b False) ↔ (a ∨ ¬b) := by
  simp [test] at * <;> grind

end Talmud.TwilightBeddingRisk
