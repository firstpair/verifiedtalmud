import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 50a:8. Abaye reports ages six for Scripture and ten for Mishnah.
MODEL: Interpret ages as minimum completed years for the stated study stages only.
-/
namespace Talmud.StudyReadinessStages
open Catalog

def test (v : Person) (age : Nat) (advanced : Prop) := v=«abaye» ∧ 6≤age ∧ (advanced → 10≤age)

theorem criterion (a : Nat) :
    test «abaye» a False ∧ ¬test «abaye» a True ↔ 6≤a ∧ a≤9 := by
  simp [test] at * <;> grind

theorem boundary (a k : Nat) (h : test «abaye» a False) :
    (test «abaye» (a+k) True ∧ ¬test «abaye» a True) ↔ a<10 ∧ 10-a≤k := by
  simp [test] at * <;> grind

end Talmud.StudyReadinessStages
