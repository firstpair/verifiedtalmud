import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 111b:12-14. Rav’s reported objection to indirect flavor is an inference from the ointment episode. The Gemara challenges that inference.
MODEL: Compare apparent rulings in the fish case while allowing an unusually strong substance to be detectable independently.
-/
namespace Talmud.IndirectFlavor
open Catalog

def test (v : Person) (ordinary strong : Prop) := strong ∨ (v=«rav» ∧ ordinary)

theorem separate (a s : Prop) :
    test «rav» a s ∧ ¬test «shmuel-(amora)» a s ↔ a ∧ ¬s := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem exception (s : Prop) :
    (∀ a, test «rav» a s ↔ test «shmuel-(amora)» a s) ↔ s := by
  constructor
  · intro h; have p:=h True; simpa [test,«rav»,«shmuel-(amora)»] using p
  · intro h a; simp [test,h]

end Talmud.IndirectFlavor
