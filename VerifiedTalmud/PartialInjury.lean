import VerifiedTalmud.Catalog

namespace Talmud.PartialInjury
open Catalog
set_option autoImplicit false

def admission (speaker : Person) (claimed conceded : Nat) :=
  speaker = «rabbi-yehudah-b-ilai» ∧ 0 < conceded ∧ conceded < claimed

theorem possible (n : Nat) :
    (∃ k, admission «rabbi-yehudah-b-ilai» n k) ↔ 2 ≤ n := by
  simp only [admission,true_and]
  constructor
  · rintro ⟨k,a,b⟩
    omega
  · intro h
    exact ⟨1,by omega,by omega⟩

theorem unique (n : Nat) :
    (admission «rabbi-yehudah-b-ilai» n 1 ∧ (∀ k, admission «rabbi-yehudah-b-ilai» n k → k = 1)) ↔ n = 2 := by
  simp only [admission,true_and]
  constructor
  · rintro ⟨h,g⟩
    have a := g 2
    omega
  · intro h
    exact ⟨by omega, fun k a => by omega⟩

end Talmud.PartialInjury
