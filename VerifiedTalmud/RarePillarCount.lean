import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 17a:5-6. Rabbi Zeira reconsiders the elder’s dancing after an honor traditionally granted to only one or two per generation.
MODEL: Count Rabbi Shmuel bar Yitzhak as one reported recipient in his generation with n others, and t the full count. Do not infer a necessary cause for the distinction.
-/
namespace Talmud.RarePillarCount
open Catalog

def test (v w : Person) (n t : Nat) := v=«rabbi-shmuel-b-yitzhak» ∧ w=«rav-zera» ∧ (1+n=t ∧ (t=1 ∨ t=2))

theorem criterion (n t : Nat) (h : test «rabbi-shmuel-b-yitzhak» «rav-zera» n t) :
    n≤1 ∧ (0<n ↔ t=2) := by
  simp [test,«rabbi-shmuel-b-yitzhak»,«rav-zera»] at * <;> omega

theorem boundary (n t k : Nat) (h : test «rabbi-shmuel-b-yitzhak» «rav-zera» n t) :
    test «rabbi-shmuel-b-yitzhak» «rav-zera» (n+k) (t+k) ↔ k≤2-t := by
  simp [test,«rabbi-shmuel-b-yitzhak»,«rav-zera»] at * <;> omega

end Talmud.RarePillarCount
