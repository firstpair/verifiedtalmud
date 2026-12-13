import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 57a:5-7. Two reports of Rava contrast a fig-bulk in one spot with combination across two or three spots.
MODEL: Use hundredths of a fig-bulk fully cooked on one side. Treat the single-spot limitation as an inference in the first version.
-/
namespace Talmud.JoinedSpots
open Catalog

def test (v : Person) (combine : Bool) (a b c : Nat) := v=«rava» ∧ 100≤(if combine then a+b+c else max a (max b c))

theorem difference (a b c : Nat) :
    (test «rava» true a b c ∧ ¬test «rava» false a b c) ↔ 100≤a+b+c ∧ a<100 ∧ b<100 ∧ c<100 := by
  simp [test] at * <;> omega

theorem minimumPeak (n : Nat) :
    (∃ a b c, test «rava» true a b c ∧ a≤n ∧ b≤n ∧ c≤n) ↔ 34≤n := by
  constructor
  · rintro ⟨a,b,c,h,k⟩; simp [test] at h; omega
  · intro p; exact ⟨34,33,33,by simp [test]; omega⟩

end Talmud.JoinedSpots
