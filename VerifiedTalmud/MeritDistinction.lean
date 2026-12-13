import VerifiedTalmud.Catalog

namespace Talmud.MeritDistinction
open Catalog
set_option autoImplicit false

/- Treat reward values as ordinal ranks only. -/
def reconciles (comparison witness : Person) (voluntary required : Nat) :=
  comparison = «rabbi-chanina-b-chama» ∧ witness = «rabbi-meir» ∧
  0 < voluntary ∧ voluntary < required

theorem rank_gap (n : Nat) :
    (∃ k, reconciles «rabbi-chanina-b-chama» «rabbi-meir» k n) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨k,_,_,a,b⟩
    omega
  · intro h
    exact ⟨1,rfl,rfl,by omega⟩

theorem scale (x y t : Nat) (h : reconciles «rabbi-chanina-b-chama» «rabbi-meir» x y) :
    reconciles «rabbi-chanina-b-chama» «rabbi-meir» (x+t) (y+t) ∧ x+t ≠ 0 := by
  simp [reconciles] at *
  omega

end Talmud.MeritDistinction
