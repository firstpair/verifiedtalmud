import VerifiedTalmud.Catalog

namespace Talmud.LulavStages
open Catalog
set_option autoImplicit false

/- Stages 0,1,2 stand for return, addition, exchange respectively.
   Days 0,1,2 stand for Sabbath, festival, intermediate day. -/
def allowed (p : Person) (day action : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ day ≤ 2 ∧ action ≤ day

theorem common (a : Nat) :
    (∀ d, d ≤ 2 → allowed «rabbi-yehudah-b-ilai» d a) ↔ a = 0 := by
  constructor
  · intro h
    exact Nat.eq_zero_of_le_zero (h 0 (by decide)).2.2
  · rintro rfl d hd
    exact ⟨rfl,hd,Nat.zero_le _⟩

theorem combine (d a b : Nat) :
    allowed «rabbi-yehudah-b-ilai» d (max a b) ↔ allowed «rabbi-yehudah-b-ilai» d a ∧ allowed «rabbi-yehudah-b-ilai» d b := by
  simp [allowed]
  omega

end Talmud.LulavStages
