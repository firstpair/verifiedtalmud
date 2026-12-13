import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 137b:8-9. Samuel’s single grain is distinguished from rabbinic proportions for produce of different obligation.
MODEL: Use positive integral piles and weak lower bounds for the one-fortieth and one-sixtieth comparisons. The single grain is Samuel’s Torah measure, not an attribution of the later distinction.
-/
namespace Talmud.GrainAndTerumaRatios
open Catalog

def test (v : Person) (b c : Prop) (x y : Nat) := v=«shmuel-(amora)» ∧ (0<x ∧ (b ∧ 1≤y ∨ ¬b ∧ (c ∧ x≤40*y ∨ ¬c ∧ x≤60*y)))

theorem criterion (x : Nat) :
    test «shmuel-(amora)» True False x 1 ∧ ¬test «shmuel-(amora)» False False x 1 ↔ 60<x := by
  simp [test] at * <;> omega

theorem boundary (x y : Nat) :
    test «shmuel-(amora)» False False x y ∧ ¬test «shmuel-(amora)» False True x y ↔ 40*y<x ∧ x≤60*y := by
  simp [test] at * <;> omega

end Talmud.GrainAndTerumaRatios
