import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:4:2. Rabbi Yoḥanan allows use from both sides of the ledge at ten by four, excluding exchange.
MODEL: Read the dimensions as minima in handbreadths. Model extension of either dimension independently.
-/
namespace Talmud.CommonLedge
open Catalog

def test (v : Person) (h w : Nat) (swap : Prop) := v=«rabbi-yochanan-b-napacha» ∧ 10≤h ∧ 4≤w ∧ ¬swap

theorem repair (h w k : Nat) :
    (∃ a b, a+b≤k ∧ test «rabbi-yochanan-b-napacha» (h+a) (w+b) False) ↔ 10-h+(4-w)≤k := by
  constructor
  · rintro ⟨a,b,p,t⟩; unfold test at t; omega
  · intro p; exact ⟨10-h,4-w,p,by simp [test]; omega⟩

theorem swapBarrier (h w : Nat) (s : Prop) :
    (∃ a, test «rabbi-yochanan-b-napacha» (h+a) (w+a) s) ↔ ¬s := by
  constructor
  · rintro ⟨a,t⟩; exact t.2.2.2
  · intro p; exact ⟨10,rfl,by omega,by omega,p⟩

end Talmud.CommonLedge
