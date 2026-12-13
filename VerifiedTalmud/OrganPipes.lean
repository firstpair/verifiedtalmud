import VerifiedTalmud.Catalog

namespace Talmud.OrganPipes
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 5:6:6.
MODELING: Rav and Samuel are named jointly. The passage does not say which speaker gave which factorization. Count hole and sound combinations as in the passage. A blocked-hole example is conditional arithmetic only. -/

def pair (a b : Person) (holes voices : Nat) :=
  a = rav ∧ b = «shmuel-(amora)» ∧
    ((holes=10 ∧ voices=100) ∨ (holes=100 ∧ voices=10))

theorem invariant (h v : Nat) (k : pair rav «shmuel-(amora)» h v) :
    h*v = 1000 ∧ pair rav «shmuel-(amora)» v h := by
  rcases k.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [pair]

theorem notDetermined :
    ∃ h v x y, pair rav «shmuel-(amora)» h v ∧ pair rav «shmuel-(amora)» x y ∧
      h*v = x*y ∧ h ≠ x := by
  exact ⟨10,100,100,10,by simp [pair]⟩

theorem missingHole (h v : Nat) (k : pair rav «shmuel-(amora)» h v) :
    (h-1)*v + v = 1000 ∧ ((h-1)*v = 900 ↔ h=10) := by
  rcases k.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

end Talmud.OrganPipes
