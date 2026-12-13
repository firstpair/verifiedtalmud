import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 23b:8. Rav Aha son of Rav Ika infers separate obligations from specifying wine, oil and honey under importunity.
MODEL: Within this reading count each named kind consumed once, using zero-one indicators. Exclude repeated acts of the same kind.
-/
namespace Talmud.ThreeDrinksOathCount
open Catalog

def test (v : Person) (a b c t : Nat) := v=«rav-aha-b-rav-iqa» ∧ (a≤1 ∧ b≤1 ∧ c≤1 ∧ t=a+b+c)

theorem criterion (a b c t : Nat) (h : test «rav-aha-b-rav-iqa» a b c t) :
    t≤3 ∧ (t=3 ↔ a=1 ∧ b=1 ∧ c=1) := by
  simp [test] at * <;> omega

theorem boundary (a b c t : Nat) (h : test «rav-aha-b-rav-iqa» a b c t) :
    test «rav-aha-b-rav-iqa» (1-a) (1-b) (1-c) (3-t) ∧ (t=2 → a=0 ∨ b=0 ∨ c=0) := by
  simp [test] at * <;> omega

end Talmud.ThreeDrinksOathCount
