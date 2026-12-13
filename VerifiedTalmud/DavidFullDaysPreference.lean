import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:7:19. Rabbi Samuel bar Nahman explains David’s full days by preferring his justice to later offerings.
MODEL: Use a hypothetical additive ranking for one-for-one substitution of days. Assume a constant positive advantage a for justice and common baseline b. Compare k retained days against k displaced days.
-/
namespace Talmud.DavidFullDaysPreference
open Catalog

def test (v w : Person) (a b k : Nat) := v=«rabbi-shmuel-b-nahmani» ∧ w=«king-david» ∧ (0<a ∧ k*b<k*(b+a))

theorem criterion (a b k : Nat) (h : 0<a) :
    test «rabbi-shmuel-b-nahmani» «king-david» a b k ↔ 0<k := by
  simp [test,Nat.mul_add,Nat.mul_pos_iff_of_pos_right h,h]

theorem boundary (a b k : Nat) (h : test «rabbi-shmuel-b-nahmani» «king-david» a b k) :
    k*(b+a)-k*b=k*a ∧ k≤k*a := by
  simp [test] at h
  rw [Nat.mul_add, Nat.add_sub_cancel_left]
  exact ⟨rfl, Nat.le_mul_of_pos_right _ h.1⟩

end Talmud.DavidFullDaysPreference
