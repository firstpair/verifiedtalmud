import VerifiedTalmud.NazirAbroad
import VerifiedTalmud.Catalog

namespace Talmud.HelenaDifference
open Catalog
set_option autoImplicit false

open NazirAbroad

def triple (queen : Person) (t : Nat) (a : Account) :=
  queen = «queen-helena» ∧ duration t a = 3*t

theorem paired (t : Nat) (h : 60 < t) (a b : Account) :
    (fits «rabbi-yehudah-b-ilai» «queen-helena» t a ∧ triple «queen-helena» t b) ↔
    a = .hillelClean ∧ b = .hillelFull := by
  rw [long_term_unique t h]
  cases b <;> simp [triple,duration] <;> omega

theorem difference (t : Nat) (a b : Account)
    (x : fits «rabbi-yehudah-b-ilai» «queen-helena» t a)
    (y : triple «queen-helena» t b) :
    duration t b - duration t a = t ∧ (a = b → t = 0) := by
  unfold fits at x
  unfold triple at y
  constructor
  · omega
  · rintro rfl
    omega

theorem one_month_collision :
    ∃ a b : Account, a ≠ b ∧ triple «queen-helena» 30 a ∧ triple «queen-helena» 30 b := by
  exact ⟨.hillelFull,.shammaiFull,by simp [triple,duration]⟩

end Talmud.HelenaDifference
