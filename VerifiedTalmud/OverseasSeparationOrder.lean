import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:4:13. Samuel allows eating before later separation for overseas portions.
MODEL: Assume a fixed required portion and no replenishment. Test feasibility of reservation through successive meals.
-/
namespace Talmud.OverseasSeparationOrder
open Catalog

def test (v : Person) (stock first second due : Nat) := v=«shmuel-(amora)» ∧ first+second+due≤stock

theorem criterion (s f b d : Nat) (_h : test «shmuel-(amora)» s f 0 d) :
    test «shmuel-(amora)» s f b d ↔ b≤s-f-d := by
  simp [test] at * <;> grind

theorem boundary (s f b d : Nat) :
    test «shmuel-(amora)» s f b d ↔ test «shmuel-(amora)» s d f b := by
  simp [test] at * <;> grind

end Talmud.OverseasSeparationOrder
