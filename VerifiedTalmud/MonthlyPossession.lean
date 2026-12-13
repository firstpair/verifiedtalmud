import VerifiedTalmud.Catalog

namespace Talmud.MonthlyPossession
open Catalog
set_option autoImplicit false

def award (p : Person) (elapsed half : Nat) :=
  if p = «shmuel-(amora)» then (2-elapsed)*half else 0

theorem complement (e h : Nat) (limit : e ≤ 2) :
    award «shmuel-(amora)» e h + award «shmuel-(amora)» (2-e) h = 2*h := by
  have casesE : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases casesE with h₁ | h₁ | h₁ <;> subst e <;> simp [award] <;> omega

theorem identify (a b h : Nat) (pos : 0 < h) (x : a ≤ 2) (y : b ≤ 2) :
    award «shmuel-(amora)» a h = award «shmuel-(amora)» b h ↔ a=b := by
  have x₁ : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have y₁ : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases x₁ with rfl | rfl | rfl <;> rcases y₁ with rfl | rfl | rfl <;> simp [award] <;> omega

end Talmud.MonthlyPossession
