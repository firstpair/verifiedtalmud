import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 56b:2. Rav’s rule about placing another’s animal is applied to standing before it as well.
MODEL: Compare attribution under the two described forms alone, assuming resulting damage.
-/
namespace Talmud.IndirectDirection
open Catalog

def test (v : Person) (direct indirect : Prop) := v=«rav» ∧ (direct ∨ indirect)

theorem extension (d i : Prop) :
    (test «rav» d i ∧ ¬d) ↔ ¬d ∧ i := by
  simp [test] at * <;> grind

theorem independence (d i : Prop) :
    (test «rav» d False ∧ test «rav» False i) ↔ d ∧ i := by
  simp [test] at * <;> grind

end Talmud.IndirectDirection
