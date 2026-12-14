import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:4:5. The comparison preserves direction across both offerings instead of transferring the count within each animal.
MODEL: Model the four counts in order as bull above, bull below, goat above and goat below. Encode the two explicit values and both directional equalities.
-/
namespace Talmud.PairedSprinklingCounts
open Catalog

def test (a b c d : Nat) := b=7 ∧ c=1 ∧ a=c ∧ b=d

theorem criterion (a b c d : Nat) (h : test a b c d) :
    a+b=8 ∧ c+d=8 ∧ b+d=7*(a+c) := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : test a b c d) :
    ¬test b a c d ∧ a+b+c+d=b+b+c+c ∧ a≠b := by
  simp [test] at * <;> grind

end Talmud.PairedSprinklingCounts
