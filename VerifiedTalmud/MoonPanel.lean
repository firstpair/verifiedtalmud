import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 10b:5. Peleimu's timing and Rava's opposing interpretation.
MODEL: ordinary sequence of months, each either on time or delayed.
Count judge assignments, not distinct judges.
-/
namespace Talmud.MoonPanel
open Catalog

def seats (v : Person) (timely delayed total : Nat) :=
  (v = «peleimu» ∧ total = 3*delayed) ∨ (v = «rava» ∧ total = 3*timely)

theorem coincidence (t d : Nat) :
    (∃ x, seats «peleimu» t d x ∧ seats «rava» t d x) ↔ t = d := by
  simp [seats,«peleimu»,«rava»]
  omega

theorem complement (t d a b : Nat) (x : seats «peleimu» t d a) (y : seats «rava» t d b) :
    a+b = 3*(t+d) ∧ (a=b → (t+d)%2=0) := by
  simp [seats,«peleimu»,«rava»] at *
  omega

theorem reconstruct (a b : Nat) :
    (∃ t d, seats «peleimu» t d a ∧ seats «rava» t d b) ↔ a%3=0 ∧ b%3=0 := by
  constructor
  · rintro ⟨t,d,h,k⟩
    simp [seats,«peleimu»,«rava»] at *
    omega
  · intro h
    exact ⟨b/3,a/3,by simp [seats,«peleimu»,«rava»]; omega⟩

end Talmud.MoonPanel
