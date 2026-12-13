import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 26b:11. Rabbah links a two-party question to a dispute introduced by a ten-party example with simultaneous and successive forms.
MODEL: This side stops before the opinions. Let x and y be rival liability counts in a ten-participant comparison, each bounded by ten. Test the transfer hypothesis that the difference concerns a single distinguished role with matching decisions on the remaining nine. No ruling is supplied.
-/
namespace Talmud.SharedLiabilityQuestion
open Catalog

def test (v : Person) (x y a b : Nat) := v=«rabbah-b-nachmani» ∧ (a≤9 ∧ b≤9 ∧ a=b ∧ a≤x ∧ x≤a+1 ∧ b≤y ∧ y≤b+1 ∧ x≠y)

theorem criterion (x y a b : Nat) (q : test «rabbah-b-nachmani» x y a b) :
    (x=y+1 ∨ y=x+1) ∧ x≤10 ∧ y≤10 := by
  simp [test] at * <;> grind

theorem boundary (x y a b : Nat) (q : test «rabbah-b-nachmani» x y a b) :
    a=min x y ∧ (a=0 ↔ x+y=1) := by
  simp [test] at * <;> omega

end Talmud.SharedLiabilityQuestion
