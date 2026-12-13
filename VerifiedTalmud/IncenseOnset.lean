import VerifiedTalmud.Catalog

namespace Talmud.IncenseOnset
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:6:6.
MODELING: Zeira reports Rav Jeremiah’s smoke onset as the time to bless. Model reaching the trigger without implying a second duty after it has been fulfilled. -/

def reached (p : Person) (smoke : Nat) (nowTick : Nat) := p=«rav-zera» ∧ smoke≤nowTick

theorem firstChange (smoke : Nat) (nowTick : Nat) : ¬reached «rav-zera» smoke nowTick ∧ reached «rav-zera» smoke (nowTick+1) ↔ smoke=nowTick+1 := by
  unfold reached at *
  grind

theorem waitingTime (smoke : Nat) (nowTick : Nat) (delay : Nat) : nowTick<smoke → (reached «rav-zera» smoke (nowTick+delay) ↔ smoke-nowTick≤delay) := by
  unfold reached at *
  grind

end Talmud.IncenseOnset
