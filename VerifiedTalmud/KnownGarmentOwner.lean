import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 20b:4. Shmuel includes garments spread on a wall. Pappa adds knowledge of the owner, supported by Rava’s wording argument.
MODEL: Compare the location extension alone with the qualified rule on colored garments in the two cited settings.
-/
namespace Talmud.KnownGarmentOwner
open Catalog

def test (v : Person) (worn wall known : Prop) := (worn ∨ wall) ∧ (v=«shmuel-(amora)» ∨ v=«rav-pappa» ∧ known)

theorem criterion (w l k : Prop) :
    test «shmuel-(amora)» w l k ∧ ¬test «rav-pappa» w l k ↔ (w ∨ l) ∧ ¬k := by
  simp [test,«shmuel-(amora)»,«rav-pappa»] at * <;> grind

theorem boundary (w k : Prop) :
    test «rav-pappa» w True k ∧ ¬test «rav-pappa» w False k ↔ k ∧ ¬w := by
  simp [test,«shmuel-(amora)»,«rav-pappa»] at * <;> grind

end Talmud.KnownGarmentOwner
