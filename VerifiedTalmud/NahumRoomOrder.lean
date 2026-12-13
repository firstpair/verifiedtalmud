import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 21a:8. Nahum of Gam Zu promises that the house will stand during his presence and orders the belongings removed first.
MODEL: Model the last belongings removal, departure and collapse in strictly ordered event slots, with collapse after departure as the only guarantee.
-/
namespace Talmud.NahumRoomOrder
open Catalog

def test (v : Person) (d c : Nat) := v=«nahum-of-gamzo» ∧ (d<c)

theorem criterion (b d : Nat) :
    (∀ c : Nat, test «nahum-of-gamzo» d c → b<c) ↔ b≤d := by
  simp [test] <;> constructor
  · intro h
    have := h (d+1) (by omega)
    omega
  · omega

theorem boundary (b d c : Nat) (h : test «nahum-of-gamzo» d c) (k : b<d) :
    2≤c-b ∧ c-b=(d-b)+(c-d) := by
  simp [test] at * <;> grind

end Talmud.NahumRoomOrder
