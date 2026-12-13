import VerifiedTalmud.Catalog
/-! 54b:2. Discrete time, seller relinquishes on receipt of money, buyer acquires on delivery of the deed, absent intervening possession. -/
namespace Talmud.DeedInterim
open Catalog

def gap (p : Person) (cash deed t : Nat) := p = «shmuel-(amora)» ∧ cash ≤ t ∧ t < deed
theorem existsTime (c d : Nat) : (∃ t, gap «shmuel-(amora)» c d t) ↔ c < d := by
  constructor
  · rintro ⟨t,_,h,k⟩; omega
  · exact fun h => ⟨c,rfl,Nat.le_refl _,h⟩
theorem endpoints (c d : Nat) (h : c < d) : gap «shmuel-(amora)» c d c ∧ ¬ gap «shmuel-(amora)» c d d := by simp [gap,h]
theorem widen (a b c d t : Nat) (h : a ≤ c) (k : d ≤ b) (g : gap «shmuel-(amora)» c d t) : gap «shmuel-(amora)» a b t := by
  simp [gap] at *; omega

end Talmud.DeedInterim
