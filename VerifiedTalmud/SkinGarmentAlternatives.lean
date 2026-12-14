import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 14a:5. Rav and Shmuel offer source and benefit interpretations of garments of skin without individual assignment.
MODEL: Compare interpretations as tests on a proposed material, treating origin in skin separately from benefit to skin.
-/
namespace Talmud.SkinGarmentAlternatives
open Catalog

def test (v w : Person) (o s b : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (o ∧ s ∨ ¬o ∧ b)

theorem criterion (s b : Prop) :
    (test «rav» «shmuel-(amora)» True s b ↔ test «rav» «shmuel-(amora)» False s b) ↔ (s ↔ b) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (o s b : Prop) (h : test «rav» «shmuel-(amora)» o s b) :
    test «rav» «shmuel-(amora)» (¬o) s b ↔ s ∧ b := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.SkinGarmentAlternatives
