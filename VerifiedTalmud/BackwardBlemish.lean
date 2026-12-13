import VerifiedTalmud.Catalog

namespace Talmud.BackwardBlemish
open Catalog
set_option autoImplicit false

def dispute (asker respondent : Person) (start finish payment : Nat) :=
  asker = «pinehas-the-brother-of-mar-shmuel» ∧ respondent = «shmuel-(amora)» ∧
  start ≤ payment ∧ ¬finish ≤ payment

theorem earlier_payment (a b t : Nat) :
    dispute «pinehas-the-brother-of-mar-shmuel» «shmuel-(amora)» a b t ↔
    a ≤ t ∧ t < b := by simp [dispute]

theorem possible_iff (a b : Nat) :
    (∃ t, dispute «pinehas-the-brother-of-mar-shmuel» «shmuel-(amora)» a b t) ↔ a < b := by
  simp only [earlier_payment]
  constructor
  · rintro ⟨t,h⟩
    omega
  · exact fun h => ⟨a,Nat.le_refl _,h⟩

theorem exact_offsets (a b k : Nat) :
    dispute «pinehas-the-brother-of-mar-shmuel» «shmuel-(amora)» a b (a+k) ↔ k < b-a := by
  rw [earlier_payment]
  omega

end Talmud.BackwardBlemish
