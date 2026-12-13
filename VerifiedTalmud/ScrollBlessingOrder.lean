import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 3:7:6. Samuel favors opening, seeing and blessing over an intervening rolling up.
MODEL: Order distinct successive actions in discrete time. Compare feasibility of the two sequences before a common deadline.
-/
namespace Talmud.ScrollBlessingOrder
open Catalog

def test (v : Person) (roll : Prop) (opened blessed : Nat) := v=«shmuel-(amora)» ∧ opened+2≤blessed ∧ (roll → opened+3≤blessed)

theorem criterion (o b : Nat) :
    test «shmuel-(amora)» False o b ∧ ¬test «shmuel-(amora)» True o b ↔ b=o+2 := by
  simp [test] at * <;> grind

theorem boundary (o b : Nat) :
    test «shmuel-(amora)» False o b ↔ test «shmuel-(amora)» True o (b+1) := by
  simp [test] at * <;> grind

end Talmud.ScrollBlessingOrder
