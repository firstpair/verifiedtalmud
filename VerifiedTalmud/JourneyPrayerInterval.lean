import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 65a:16. Eleazar describes three days of abstention after returning from travel.
MODEL: Count elapsed complete days and assume a second return opens its own interval. No clock-hour rule asserted.
-/
namespace Talmud.JourneyPrayerInterval
open Catalog

def test (v : Person) (arrival now : Nat) := v=«rabbi-elazar-b-pedat» ∧ arrival≤now ∧ now<arrival+3

theorem criterion (a b : Nat) (_h : a≤b) :
    (∃ d, test «rabbi-elazar-b-pedat» a d ∧ test «rabbi-elazar-b-pedat» b d) ↔ b<a+3 := by
  constructor
  · rintro ⟨d,h,k⟩
    simp [test] at * <;> omega
  · intro h
    exact ⟨b,by simp [test] <;> omega⟩

theorem boundary (a d : Nat) :
    test «rabbi-elazar-b-pedat» a d ∧ test «rabbi-elazar-b-pedat» (a+2) d ↔ d=a+2 := by
  simp [test] at * <;> grind

end Talmud.JourneyPrayerInterval
