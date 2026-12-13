import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 94b:2-4. Rav prefers division and Shmuel judicial assignment in the same-day deed dispute.
MODEL: Restrict to an even total of twice n and model judicial assignment as granting the whole to one claimant. Do not resolve the rejected alignment of both with the same authority.
-/
namespace Talmud.SameDayJudicialDivision
open Catalog

def test (v : Person) (n x y : Nat) := x+y=2*n ∧ (v=«rav» ∧ x=y ∨ v=«shmuel-(amora)» ∧ (x=0 ∨ y=0))

theorem criterion (n x y : Nat) :
    test «rav» n x y ∧ test «shmuel-(amora)» n x y ↔ n=0 ∧ x=0 ∧ y=0 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (n x y : Nat) (h : test «shmuel-(amora)» n x y) (k : 0<n) :
    (x<n ∧ n<y) ∨ (y<n ∧ n<x) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.SameDayJudicialDivision
