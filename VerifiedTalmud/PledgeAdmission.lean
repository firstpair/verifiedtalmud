import VerifiedTalmud.Catalog

namespace Talmud.PledgeAdmission
open Catalog
set_option autoImplicit false

def partialAnswer (p : Person) (claim conceded : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ 0 < conceded ∧ conceded < claim

theorem least_claim (n : Nat) :
    (∃ k, partialAnswer «rabbi-yehudah-b-ilai» n k) ↔ 2≤n := by
  constructor
  · rintro ⟨k,_,a,b⟩
    omega
  · intro h
    exact ⟨1,rfl,by omega⟩

theorem unique_answer (n k : Nat) (h : partialAnswer «rabbi-yehudah-b-ilai» n k) :
    (∀ j, partialAnswer «rabbi-yehudah-b-ilai» n j → j=k) ↔ n=2 := by
  unfold partialAnswer at *
  constructor
  · intro f
    have x := f 1 ⟨rfl,by omega⟩
    have y := f (n-1) ⟨rfl,by omega⟩
    omega
  · intro hn j hj
    omega

end Talmud.PledgeAdmission
