import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 12a:8. Rav and Shmuel disagree on the wisdom of courting distant subjects before local ones.
MODEL: Without assigning sides, compare the argument that locals can be appeased later with the contrary need for local support in case of revolt. Test the remote-first order under each rationale.
-/
namespace Talmud.FeastPriorityDilemma
open Catalog

def test (v w : Person) (m l r s : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ ((m ∧ l) ∨ (¬m ∧ ¬(r ∧ s)))

theorem criterion (l r s : Prop) :
    test «rav» «shmuel-(amora)» True l r s ∧ ¬test «rav» «shmuel-(amora)» False l r s ↔ l ∧ r ∧ s := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (l r : Prop) :
    test «rav» «shmuel-(amora)» False l r False ∧ ¬test «rav» «shmuel-(amora)» False l r True ↔ r := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FeastPriorityDilemma
