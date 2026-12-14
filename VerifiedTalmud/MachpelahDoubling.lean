import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 53a:4-5. The accounts of Rav and Shmuel contrast stacked chambers with rooms one inside the other.
MODEL: Do not identify the speakers. Compare two proposed criteria for literal doubling, having two rooms and vertical duplication specifically. Track which criterion calls for an additional explanation.
-/
namespace Talmud.MachpelahDoubling
open Catalog

def test (v w : Person) (s d h : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ ((h ↔ (s → d)))

theorem criterion (d h : Prop) :
    test «rav» «shmuel-(amora)» False d h ∧ ¬test «rav» «shmuel-(amora)» True d h ↔ h ∧ ¬d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s h : Prop) :
    test «rav» «shmuel-(amora)» s True h ∧ test «rav» «shmuel-(amora)» s False h ↔ ¬s ∧ h := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.MachpelahDoubling
