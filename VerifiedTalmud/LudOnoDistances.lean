import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 111b:23. Yaakov ben Dostai reports a three-mil route. Reish Lakish reports a sixteen-mil side at Tzippori.
MODEL: Compare linear lengths only by fitting whole stretches and a nonnegative remainder strictly smaller than one route. No identification of the two locations.
-/
namespace Talmud.LudOnoDistances
open Catalog

def test (v : Person) (length : Nat) := (v=«rebbi-jacob-b-dositheos» ∧ length=3) ∨ (v=«rabbi-shimon-b-lakish» ∧ length=16)

theorem criterion (l s q r : Nat) (a : test «rebbi-jacob-b-dositheos» l) (b : test «rabbi-shimon-b-lakish» s) (h : r<l) :
    q*l+r=s ↔ q=5 ∧ r=1 := by
  simp [test,«rebbi-jacob-b-dositheos»,«rabbi-shimon-b-lakish»] at * <;> subst_vars <;> omega

theorem boundary (l s : Nat) (a : test «rebbi-jacob-b-dositheos» l) (b : test «rabbi-shimon-b-lakish» s) :
    5*l<s ∧ s<6*l ∧ 4*s=21*l+1 := by
  simp [test,«rebbi-jacob-b-dositheos»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.LudOnoDistances
