import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:3:12. The opposing permissions for hot water are assigned by Samuel’s separate teaching on face, hands and feet.
MODEL: Use broad to mean the whole body limb by limb. Treat the two initial attributions as exclusive.
-/
namespace Talmud.BathingViewIdentification
open Catalog

def test (v : Person) (other : Person) (ravBroad samuelBroad : Prop) := v=«rav» ∧ other=«shmuel-(amora)» ∧ (ravBroad ↔ ¬samuelBroad)

theorem criterion (r s : Prop) :
    test «rav» «shmuel-(amora)» r s ∧ ¬s ↔ r ∧ ¬s := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r s : Prop) (_h : test «rav» «shmuel-(amora)» r s) :
    test «rav» «shmuel-(amora)» s r ∧ ¬(r ↔ s) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.BathingViewIdentification
