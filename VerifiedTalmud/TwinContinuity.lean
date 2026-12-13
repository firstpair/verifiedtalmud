import VerifiedTalmud.Catalog

namespace Talmud.TwinContinuity
open Catalog
set_option autoImplicit false

/- A candidate rival case has an interruption strictly inside
   the count. The baraita rejects resuming a dispersed count. -/
def rival (elapsed : Nat) :=
  0 < elapsed ∧ ∃ remaining, 0 < remaining ∧ elapsed + 7 + remaining = 66

def exclusive (p : Person) (continuous : Prop) (elapsed : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ continuous ∧ ¬rival elapsed

theorem interval (n : Nat) : rival n ↔ 1 ≤ n ∧ n ≤ 58 := by
  constructor
  · rintro ⟨h,m,a,b⟩
    omega
  · intro h
    exact ⟨by omega,59-n,by omega,by omega⟩

theorem twins (n : Nat) (h : 19 ≤ n ∧ n ≤ 20) :
    ¬exclusive «rabbi-yehudah-b-ilai» True n ∧
    (∃ remaining, n + remaining = 66 ∧ n + 7 + remaining = 73) := by
  have hr := (interval n).mpr (by omega)
  exact ⟨fun g => g.2.2 hr,66-n,by omega,by omega⟩

end Talmud.TwinContinuity
