import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 10:1:16. Samuel’s thirty-day protection of an unspecified loan is placed beside Rav Yehuda’s discussion of approaching release.
MODEL: Suppose remission occurs at date e and that it ends collection for this loan. Let x be origination and t demand, counting completed days. Do not resolve disputed debt classifications.
-/
namespace Talmud.DemandBeforeRemission
open Catalog

def test (v w : Person) (x e t : Nat) := v=«shmuel-(amora)» ∧ w=«rav-yehudah-b-yechezkel» ∧ (x+30≤t ∧ t<e)

theorem criterion (x e t : Nat) (q : test «shmuel-(amora)» «rav-yehudah-b-yechezkel» x e t) :
    31≤e-x ∧ test «shmuel-(amora)» «rav-yehudah-b-yechezkel» x e (x+30) ∧ test «shmuel-(amora)» «rav-yehudah-b-yechezkel» x e (e-1) := by
  simp [test,«shmuel-(amora)»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (x e t k : Nat) (q : test «shmuel-(amora)» «rav-yehudah-b-yechezkel» x e t) :
    test «shmuel-(amora)» «rav-yehudah-b-yechezkel» (x+k) e t ↔ k≤t-x-30 := by
  simp [test,«shmuel-(amora)»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.DemandBeforeRemission
