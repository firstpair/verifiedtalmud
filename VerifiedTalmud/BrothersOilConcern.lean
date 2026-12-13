import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 5b:24-26. Aaron fears independent liability after Moses is cleared. The second response extends the acquittal to Aaron.
MODEL: Model two readings of the assurance without presupposing transfer between the brothers.
-/
namespace Talmud.BrothersOilConcern
open Catalog

def test (v : Person) (mosesFault aaronFault : Prop) := v=«moses» ∧ ¬mosesFault ∨ v=«aaron» ∧ (¬mosesFault → ¬aaronFault)

theorem criterion (m a : Prop) :
    test «moses» m a ∧ ¬test «aaron» m a ↔ ¬m ∧ a := by
  simp [test,«moses»,«aaron»] at * <;> grind

theorem boundary (m a : Prop) :
    test «moses» m a ∧ test «aaron» m a ↔ ¬(m ∨ a) := by
  simp [test,«moses»,«aaron»] at * <;> grind

end Talmud.BrothersOilConcern
