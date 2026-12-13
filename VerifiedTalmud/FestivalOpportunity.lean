import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 40b:9-11. Rabbi Yehoshua’s seven days are Passover. The Gemara tests a reading about the blessing for time by allowing a later recital.
MODEL: Represent the proposed reading as one recital on the first available day. No decision on which blessing is meant.
-/
namespace Talmud.FestivalOpportunity
open Catalog

def test (v : Person) (missed day : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ day=missed+1 ∧ day≤7

theorem opportunity (m : Nat) :
    (∃ d, test «rabbi-yehoshua-b-hananyah» m d) ↔ m<7 := by
  constructor
  · rintro ⟨d,p⟩; unfold test at p; omega
  · intro h; exact ⟨m+1,by simp [test]; omega⟩

theorem distinguish (a b : Nat) :
    (∃ m, test «rabbi-yehoshua-b-hananyah» m a ∧ test «rabbi-yehoshua-b-hananyah» m b) ↔ a=b ∧ 0<a ∧ a≤7 := by
  constructor
  · rintro ⟨m,h,k⟩; simp [test] at *; omega
  · intro h; exact ⟨a-1,by simp [test]; omega⟩

end Talmud.FestivalOpportunity
