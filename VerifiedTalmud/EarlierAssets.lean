import VerifiedTalmud.Catalog

namespace Talmud.EarlierAssets
open Catalog
set_option autoImplicit false

def effective (p : Person) (acquired marriage sold : Nat) :=
  p = «rabban-gamliel» ∧ acquired < marriage ∧ marriage < sold

theorem gap (a s : Nat) :
    (∃ m, effective «rabban-gamliel» a m s) ↔ a+2 ≤ s := by
  constructor
  · rintro ⟨m,h⟩
    unfold effective at h
    omega
  · exact fun h => ⟨a+1,rfl,by omega,by omega⟩

theorem movable (a m s d : Nat) (h : effective «rabban-gamliel» a m s) :
    effective «rabban-gamliel» (a+d) m s ↔ d < m-a := by
  unfold effective at *
  grind

end Talmud.EarlierAssets
