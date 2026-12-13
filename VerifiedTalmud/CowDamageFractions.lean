import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 46b:15. Rava challenges the reading of half and quarter damages as quarter and eighth.
MODEL: Compare the two quoted pairs in integral units for losses divisible by eight. These pairs are textual alternatives, not cumulative awards.
-/
namespace Talmud.CowDamageFractions
open Catalog

def test (v : Person) (d a b : Nat) := v=«rava» ∧ (8 ∣ d ∧ 2*a=d ∧ 4*b=d)

theorem criterion (d a b : Nat) (h : test «rava» d a b) :
    a=d/4+b ∧ b=d/8+d/8 := by
  simp [test] at * <;> grind

theorem boundary (d a b : Nat) (h : test «rava» d a b) :
    (a=d/4 ∨ b=d/8) ↔ d=0 := by
  simp [test] at * <;> grind

end Talmud.CowDamageFractions
