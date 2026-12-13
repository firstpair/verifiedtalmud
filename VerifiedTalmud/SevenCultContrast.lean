import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 25b:5. The cited verse enumerates two cults and the gods of five peoples while denying service to God.
MODEL: Count categories of worship, not individual deities. Distinguish enumeration from the additional negative clause.
-/
namespace Talmud.SevenCultContrast
open Catalog

def test (a b : Nat) (g : Prop) := a=2 ∧ b=5 ∧ ¬g

theorem criterion (a b : Nat) (g : Prop) (h : test a b g) :
    a+b=7 ∧ b>2*a := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (h : a+b=7) :
    (test a b False ∧ ¬test a b True) ↔ b-a=3 := by
  simp [test] at * <;> grind

end Talmud.SevenCultContrast
