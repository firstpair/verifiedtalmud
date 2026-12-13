import VerifiedTalmud.Catalog

namespace Talmud.JerusalemScale
open Catalog
set_option autoImplicit false

def permitted (p : Person) (old enlarged : Nat) :=
  p = «shmuel-(amora)» ∧ old ≤ enlarged ∧ 6*(enlarged-old) ≤ enlarged

theorem ratio (a b : Nat) :
    permitted «shmuel-(amora)» a b ↔ a ≤ b ∧ 5*b ≤ 6*a := by
  simp [permitted]
  omega

theorem maximal (a b : Nat) (h : 5*b = 6*a) :
    permitted «shmuel-(amora)» a b ∧ ∀ c, permitted «shmuel-(amora)» a c → c ≤ b := by
  simp only [ratio]
  exact ⟨by omega,fun c h => by omega⟩

theorem units (old newUnit : Nat) (h : 5*newUnit = 6*old) :
    ∃ tick, old = 5*tick ∧ newUnit = 6*tick ∧ permitted «shmuel-(amora)» old newUnit := by
  refine ⟨newUnit-old,by omega,by omega,?_⟩
  rw [ratio]
  omega

end Talmud.JerusalemScale
