import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 96b:10-13. Rav and Shmuel differ over equating the minor’s act with an adult’s betrothal.
MODEL: Distinguish the equation from the separate decree affecting the co-wife. Test exclusion through that decree for adult and minor cases, without attributing the decree itself to either speaker.
-/
namespace Talmud.CoWifeDecreeFactor
open Catalog

def test (v : Person) (a d : Prop) := d ∧ (v=«rav» ∧ a ∨ v=«shmuel-(amora)»)

theorem criterion (a d : Prop) :
    test «shmuel-(amora)» a d ∧ ¬test «rav» a d ↔ d ∧ ¬a := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (d : Prop) :
    ((test «shmuel-(amora)» False d ↔ test «shmuel-(amora)» True d) ∧ (test «rav» False d ↔ test «rav» True d)) ↔ ¬d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.CoWifeDecreeFactor
